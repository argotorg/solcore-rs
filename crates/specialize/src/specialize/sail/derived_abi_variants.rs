//! Write the bodies of the solver's derived ABI clauses of an ADT with the
//! variant codec (two or more constructors, `ABIEncode` visible), as the
//! specializer builds them (`specialize/derived_abi.rs`,
//! `build_variant_abi_function`). A constructor's payload is its field product
//! `rep_i` (`derived_generic_plan`'s arms):
//! - `isStatic` is `and` of the payloads', and `headSize` is `32 +` the widest
//!   payload head when static, else 32.
use super::{derived_storage::Delegation, derived_storage::Method, *};

impl<'db> Writer<'db> {
    /// Whether the ADT has the variant codec: its module has a derived
    /// `ABIEncode` clause of it.
    pub(super) fn abi_variant(&self, adt: DefId<'db>) -> bool {
        let db = self.db();
        let Some(info) = self.driver.adts.get(&adt) else {
            return false;
        };
        let Some(env) = self
            .driver
            .module_trait_envs
            .get(&info.module.def_id_value(db))
        else {
            return false;
        };
        env.clauses(db).iter().any(|clause| {
            matches!(clause.origin,
                hir_ty::ClauseOrigin::Derived(DerivedClauseKind::AbiEncode { adt: of }) if of == adt)
        })
    }

    /// The variant codec's clauses written as impls.
    pub(super) fn variant_written(&self, kind: &DerivedClauseKind<'db>) -> bool {
        matches!(kind, DerivedClauseKind::AbiAttribs { .. })
    }

    /// A trait method's call with its evidence.
    fn variant_method_call(
        &self,
        class: DefId<'db>,
        method: &str,
        proof: SailJson,
        args: Vec<(SailJson, Ty<'db>)>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let (args, params): (Vec<_>, Vec<_>) = args.into_iter().unzip();
        Ok(node(
            "call",
            vec![
                (
                    "callee",
                    node(
                        "method",
                        vec![
                            ("trait", s(self.def_name(class))),
                            ("method", s(method)),
                            ("evidence", proof),
                            ("own", a(vec![])),
                            ("ty", self.ty(Ty::function(db, params, ret))?),
                        ],
                    ),
                ),
                ("args", a(args)),
                ("ty", self.ty(ret)?),
            ],
        ))
    }

    /// A call of std's function `name` of `module` at the arguments' types,
    /// its assumptions' evidence from `proof`.
    fn variant_std_call(
        &self,
        module: &str,
        name: &str,
        args: Vec<(SailJson, Ty<'db>)>,
        ret: Ty<'db>,
        proof: &dyn Fn(Pred<'db>) -> R<SailJson>,
    ) -> R<SailJson> {
        let db = self.db();
        let Some(def) = self
            .driver
            .functions
            .keys()
            .copied()
            .find(|def| is_canonical_std_module_def_named(db, *def, module, name))
        else {
            return refuse(format!("std's function {name}, not reachable"));
        };
        let Some(scheme) = module_id_for_source_file(db, def.file(db))
            .and_then(|module| hir_ty::function_scheme(db, module, def))
        else {
            return refuse(format!("std's function {name}, without a type"));
        };
        let (args, params): (Vec<_>, Vec<_>) = args.into_iter().unzip();
        let callee_ty = Ty::function(db, params, ret);
        let mut subst = TySubst::default();
        if !subst.match_ty(db, scheme.body(db).ty(db), callee_ty) {
            return refuse(format!(
                "std's function {name} at a type that is not its own"
            ));
        }
        let evidence = scheme
            .body(db)
            .preds(db)
            .iter()
            .filter(|pred| matches!(pred.kind(db), PredKind::InClass { .. }))
            .map(|pred| proof(subst.apply_pred(db, *pred)))
            .collect::<R<Vec<_>>>()?;
        let callee =
            self.instantiated_function(def, scheme, &subst.specialization_args(), evidence)?;
        Ok(node(
            "call",
            vec![("callee", callee), ("args", a(args)), ("ty", self.ty(ret)?)],
        ))
    }

    /// The trait `name` of std's module `module`.
    fn variant_std_class(&self, module: &str, name: &str) -> R<DefId<'db>> {
        let db = self.db();
        self.driver
            .classes
            .keys()
            .copied()
            .find(|def| is_canonical_std_module_def_named(db, *def, module, name))
            .ok_or_else(|| format!("std's trait {name}, not reachable"))
    }

    fn word_lit(&self, value: u64) -> R<SailJson> {
        Ok(node(
            "lit",
            vec![
                ("int", s(value.to_string())),
                ("ty", self.ty(Ty::word(self.db()))?),
            ],
        ))
    }

    pub(super) fn derived_variant_body(
        &self,
        d: &Delegation<'db>,
        kind: &DerivedClauseKind<'db>,
        method: &Method<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let info = &self.driver.adts[&d.adt];
        let plan = derived_generic_plan(db, info.module, info.adt)
            .ok_or("a variant codec without its Generic plan")?;
        let evidence = BodyEvidence {
            w: self,
            givens: &d.givens,
            instance: None,
        };
        let proof = |class: DefId<'db>, main: Ty<'db>, args: Vec<Ty<'db>>| -> R<SailJson> {
            let goal = Pred::in_class(db, ClassId::User(class), main, args);
            evidence.evidence(&self.solve(d.env, goal)?)
        };
        let std_proof =
            |pred: Pred<'db>| -> R<SailJson> { evidence.evidence(&self.solve(d.env, pred)?) };
        let word = Ty::word(db);
        let boolean = Ty::bool(db);
        let attribs = self.variant_std_class("std", "ABIAttribs")?;
        let (proxy, _) = self.std_adt_ty("Proxy", vec![word])?;
        let proxy_of = |ty: Ty<'db>| {
            Ty::named(
                db,
                TyCtor::User(UserTyCtor {
                    def: proxy,
                    kind: UserTyCtorKind::Adt,
                }),
                vec![ty],
            )
        };
        let attr = |rep: Ty<'db>, name: &str| -> R<SailJson> {
            let ret = if name == "isStatic" { boolean } else { word };
            let value = self.ctor_node(proxy, 0, self.ty(proxy_of(rep))?);
            self.variant_method_call(
                attribs,
                name,
                proof(attribs, rep, vec![])?,
                vec![(value, proxy_of(rep))],
                ret,
            )
        };
        let reps: Vec<Ty<'db>> = plan.from_arms.iter().map(|arm| arm.product_rep).collect();
        if reps.len() < 2 {
            return refuse("a variant codec with fewer than two constructors");
        }
        let mut is_static = attr(reps[0], "isStatic")?;
        for rep in &reps[1..] {
            is_static = self.variant_std_call(
                "std",
                "and",
                vec![(is_static, boolean), (attr(*rep, "isStatic")?, boolean)],
                boolean,
                &std_proof,
            )?;
        }
        let mut widest = attr(reps[0], "headSize")?;
        for rep in &reps[1..] {
            widest = self.variant_std_call(
                "std",
                "maxWord",
                vec![(widest, word), (attr(*rep, "headSize")?, word)],
                word,
                &std_proof,
            )?;
        }
        let add = self.variant_std_class("std", "Add")?;
        let inner_head = self.variant_method_call(
            add,
            "add",
            proof(add, word, vec![])?,
            vec![(self.word_lit(32)?, word), (widest, word)],
            word,
        )?;
        let ret = |value: SailJson| node("return", vec![("value", value)]);
        match (kind, method.name.as_str()) {
            (DerivedClauseKind::AbiAttribs { .. }, "isStatic") => Ok(a(vec![ret(is_static)])),
            (DerivedClauseKind::AbiAttribs { .. }, "headSize") => Ok(a(vec![node(
                "if",
                vec![
                    ("cond", is_static),
                    ("then", a(vec![ret(inner_head)])),
                    ("else", a(vec![ret(self.word_lit(32)?)])),
                ],
            )])),
            (_, other) => refuse(format!("the variant codec's method {other}")),
        }
    }
}
