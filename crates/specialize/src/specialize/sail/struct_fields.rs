//! Writes through the derived layout address just the member's slot. An
//! application-defined layout instead loads and rebuilds the whole struct.
use super::*;

impl<'db> BodyWriter<'_, 'db> {
    fn member_types(&self, adt: DefId<'db>, ty: Ty<'db>) -> R<Vec<Ty<'db>>> {
        let db = self.db();
        let info = &self.w.driver.adts[&adt];
        let resolution = self
            .w
            .driver
            .try_module_resolution(info.module)
            .ok_or("a module without name resolution")?;
        let mut vars = Vec::new();
        if let Some(owner) = adt.owner(db)
            && owner.kind(db) == DefKind::Contract
        {
            let (_, contract) = self.w.contract_of(owner)?;
            vars.extend(type_var_bindings(owner, contract.ty_param_elems(db)));
        }
        vars.extend(hir_nameres::type_var_bindings_from(
            adt,
            vars.len() as u32,
            info.adt.ty_param_elems(db),
        ));
        let lowerer = TypeLowering::from_item_resolutions(
            db,
            &resolution.item_resolutions,
            BinderEnv::from_type_vars(&vars),
        );
        let ctor = &info.adt.ctors(db)[0];
        let lowered = lowerer.lower_adt_ctor(info.adt, ctor);
        let mut subst = TySubst::default();
        subst.match_ty(db, lowered.ret, ty);
        let mut normalizer = AliasNormalizer::new(db, info.module, &resolution.item_resolutions);
        Ok(lowered
            .params
            .into_iter()
            .map(|t| normalizer.normalize_ty(subst.apply_ty(db, t)))
            .collect())
    }

    fn derived_member_place(
        &self,
        root: hir_nameres::FieldId<'db>,
        struct_ty: Ty<'db>,
        adt: DefId<'db>,
        members: &[Ty<'db>],
        index: usize,
        access: &str,
    ) -> R<Option<(SailJson, Ty<'db>)>> {
        let db = self.db();
        let (_, storage) = self.w.std_adt_ty("storage", vec![struct_ty])?;
        let class = self.w.std_class(access)?;
        let pred = Pred::in_class(db, ClassId::User(class), storage, vec![struct_ty]);
        if !matches!(
            self.w.solve(self.env, pred)?,
            LogicalEvidence::Derived {
                kind: DerivedClauseKind::CanStore { .. } | DerivedClauseKind::CanWrite { .. },
                ..
            }
        ) {
            return Ok(None);
        }
        let info = &self.w.driver.adts[&adt];
        let env = self.w.driver.module_trait_envs[&info.module.def_id_value(db)];
        // Derived Generic clauses and a manual representation are mutually
        // exclusive for this ADT. Verify that the selected clause is derived.
        let Some(generic) = self.w.driver.generic_class_for_module(info.module) else {
            return Ok(None);
        };
        let Some(plan) = hir_ty::derived_generic_instance_plan(db, info.module, info.adt, generic)
        else {
            return Ok(None);
        };
        let TyKind::Named { args, .. } = struct_ty.kind(db) else {
            return Ok(None);
        };
        let rep = TySubst::from_args(args.clone()).apply_ty(db, plan.rep);
        let goal = Pred::in_class(db, ClassId::User(generic), struct_ty, vec![rep]);
        if !matches!(solve(db,env,canonical_goal(db,goal)), Solution::Unique {evidence: LogicalEvidence::Derived {kind: DerivedClauseKind::Generic {adt: derived},..},..} if derived==adt)
        {
            return Ok(None);
        }
        let (module, contract) = self.w.contract_of(root.contract)?;
        let mut prefix = self.w.field_tys(module, contract)?;
        prefix.truncate(root.index.as_usize());
        prefix.extend_from_slice(&members[..index]);
        self.w
            .storage_place(module, &prefix, members[index])
            .map(Some)
    }

    pub(super) fn struct_store(
        &mut self,
        body: FuncBody<'db>,
        lhs: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
        root: hir_nameres::FieldId<'db>,
        adt: DefId<'db>,
        index: usize,
    ) -> R<SailJson> {
        let db = self.db();
        let exprs = body.exprs(db);
        let ExprKind::Field { base, .. } = exprs.get(lhs).kind else {
            unreachable!()
        };
        let ty = self.sem_ty(body, base)?;
        let fields = self.member_types(adt, ty)?;
        let read = match exprs.get(rhs).kind {
            ExprKind::BinOp { lhs: read, .. } | ExprKind::UnaryOp { expr: read, .. }
                if exprs.get(read).span == exprs.get(lhs).span =>
            {
                Some(read)
            }
            _ => None,
        };
        if let Some(read) = read
            && let Some((place, place_ty)) =
                self.derived_member_place(root, ty, adt, &fields, index, "CanStore")?
        {
            let ret = fields[index];
            let load =
                self.field_method("CanStore", "load", Ty::function(db, vec![place_ty], ret))?;
            self.compound_reads
                .insert((body, read), self.applied(load, vec![place], ret)?);
        }
        let value = self.expr(body, rhs)?;
        if let Some(read) = read {
            self.compound_reads.remove(&(body, read));
        }
        let unit = Ty::unit(db);
        if let Some((place, place_ty)) =
            self.derived_member_place(root, ty, adt, &fields, index, "CanWrite")?
        {
            let write = self.field_method(
                "CanWrite",
                "write",
                Ty::function(db, vec![place_ty, self.sem_ty(body, rhs)?], unit),
            )?;
            return Ok(node(
                "expr",
                vec![("e", self.applied(write, vec![place, value], unit)?)],
            ));
        }

        let (saved, value) = self.keep(
            LocalKey::SavedValue(body, lhs),
            "$value",
            (value, self.sem_ty(body, rhs)?),
        )?;
        let current = self.expr(body, base)?;
        let (loaded, current) =
            self.keep(LocalKey::SavedBase(body, lhs), "$struct", (current, ty))?;
        let args = fields
            .iter()
            .enumerate()
            .map(|(i, t)| {
                if i == index {
                    return Ok(value.0.clone());
                }
                Ok(node(
                    "project",
                    vec![
                        ("base", current.0.clone()),
                        ("adt", s(self.w.def_name(adt))),
                        ("ctor", n(0)),
                        ("field", n(i)),
                        ("ty", self.w.ty(*t)?),
                    ],
                ))
            })
            .collect::<R<_>>()?;
        let ctor = self.w.ctor_node(adt, 0, self.fn_ty(fields, ty)?);
        let updated = self.applied(ctor, args, ty)?;
        let (slot, slot_ty, _) = self.field_ref(root)?;
        let assign = self.field_method(
            "Assign",
            "assign",
            Ty::function(db, vec![slot_ty, ty], unit),
        )?;
        let store = self.applied(assign, vec![slot, updated], unit)?;
        Ok(node(
            "block",
            vec![(
                "body",
                a(vec![saved, loaded, node("expr", vec![("e", store)])]),
            )],
        ))
    }
}
