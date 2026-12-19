//! Write the solver's declaration-side Generic clauses. The SAIL document uses
//! the specializer's match arms under the ADT binders.
use super::*;

fn std_generic<'db>(db: &'db dyn Db, pred: Pred<'db>) -> Option<Ty<'db>> {
    match pred.kind(db) {
        PredKind::InClass {
            class: ClassId::User(class),
            main,
            ..
        } if is_canonical_std_module_def_named(db, *class, "Generic", "Generic") => Some(*main),
        _ => None,
    }
}

impl<'db> Writer<'db> {
    fn generic_name(&self, adt: DefId<'db>) -> String {
        format!("{}.impl#Generic", self.def_name(adt))
    }

    pub(super) fn generic_evidence(&self, adt: DefId<'db>, pred: Pred<'db>) -> Option<R<SailJson>> {
        let main = std_generic(self.db(), pred)?;
        Some(match main.kind(self.db()) {
            TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } if user.def == adt => self.tys(args).map(|args| {
                o(vec![
                    ("impl", s(self.generic_name(adt))),
                    ("tyArgs", args),
                    ("sub", a(vec![])),
                ])
            }),
            _ => refuse("a derived Generic proof without its ADT"),
        })
    }

    pub(super) fn generic_instances(&self, module: Module<'db>, sections: &mut Sections) {
        let db = self.db();
        let env = self.driver.module_trait_envs[&module.def_id_value(db)];
        for clause in env.clauses(db) {
            let hir_ty::ClauseOrigin::Derived(DerivedClauseKind::Generic { adt }) = clause.origin
            else {
                continue;
            };
            if adt.file(db) != module.def_id_value(db).file(db) {
                continue;
            }
            let Some(main) = std_generic(db, clause.head) else {
                continue;
            };
            let info = &self.driver.adts[&adt];
            let name = self.generic_name(adt);
            let vars = type_var_bindings(adt, info.adt.ty_param_elems(db));
            let type_params = self.type_var_names(&vars);
            let origin = o(vec![(
                "generated",
                o(vec![
                    ("kind", s("DerivedGeneric")),
                    ("from", s(self.def_name(adt))),
                ]),
            )]);
            let plan = derived_generic_plan(db, module, info.adt)
                .expect("the solver created a Generic clause from this ADT's plan");
            let mut methods = Vec::new();
            for (method, param, ret) in [("from", main, plan.rep), ("to", plan.rep, main)] {
                let function = format!("{name}.{method}");
                methods.push(o(vec![("method", s(method)), ("function", s(&function))]));
                let mut entry = vec![
                    ("name", s(&function)),
                    ("origin", origin.clone()),
                    ("typeParams", type_params.clone()),
                    ("preds", a(vec![])),
                ];
                let body = (|| {
                    entry.push((
                        "params",
                        a(vec![o(vec![
                            ("name", s("x")),
                            ("ty", self.ty(param)?),
                            ("comptime", SailJson::Bool(false)),
                        ])]),
                    ));
                    entry.push(("ret", self.ty(ret)?));
                    self.generic_body(&plan, main, method)
                })();
                match body {
                    Ok(body) => {
                        entry.push(("body", body));
                        sections.written += 1;
                    }
                    Err(reason) => {
                        entry.push(("refused", s(&reason)));
                        sections.refused.push((function, reason));
                    }
                }
                sections.functions.push(o(entry));
            }
            let mut entry = vec![
                ("name", s(name)),
                ("typeParams", type_params),
                ("preds", a(vec![])),
            ];
            match self.pred(clause.head) {
                Ok(head) => entry.extend([("head", head), ("supers", a(vec![]))]),
                Err(reason) => entry.push(("refused", s(reason))),
            }
            entry.extend([
                ("default", SailJson::Bool(false)),
                ("methods", a(methods)),
                ("origin", origin),
            ]);
            sections.impls.push(o(entry));
        }
    }

    fn generic_body(
        &self,
        plan: &hir_ty::DerivedGenericPlan<'db>,
        main: Ty<'db>,
        method: &str,
    ) -> R<SailJson> {
        let db = self.db();
        let from = method == "from";
        let param = if from { main } else { plan.rep };
        let scrutinee = node(
            "param",
            vec![("index", n(0)), ("name", s("x")), ("ty", self.ty(param)?)],
        );
        let mut next_local = 0;
        let mut arm = |ctor_index: u32,
                       product,
                       field_count: u32,
                       depth: u32,
                       wraps_inl: bool|
         -> R<SailJson> {
            // Arity matters: a single pair-valued field stays one pattern binder.
            let types = products::product_fields_exact(db, product, field_count as usize)
                .ok_or("a Generic product inconsistent with its constructor arity")?;
            let fields: Vec<_> = types
                .into_iter()
                .map(|ty| {
                    let id = next_local;
                    next_local += 1;
                    Term {
                        ty,
                        kind: TermKind::Field(id),
                    }
                })
                .collect();
            let nominal = Term {
                ty: main,
                kind: TermKind::Adt(plan.adt, ctor_index as usize, fields.clone()),
            };
            let payload = Term::product(db, fields);
            let rep = payload.wrap_sum(db, plan.rep, depth, wraps_inl)?;
            let (pat, value) = if from { (nominal, rep) } else { (rep, nominal) };
            Ok(o(vec![
                ("pats", a(vec![pat.write(self, true)?])),
                (
                    "body",
                    a(vec![node(
                        "return",
                        vec![("value", value.write(self, false)?)],
                    )]),
                ),
            ]))
        };
        let arms = if from {
            plan.from_arms
                .iter()
                .map(|a| {
                    arm(
                        a.ctor_index,
                        a.product_rep,
                        a.field_count,
                        a.inr_depth,
                        a.wraps_inl,
                    )
                })
                .collect::<R<Vec<_>>>()?
        } else {
            plan.to_arms
                .iter()
                .map(|a| {
                    arm(
                        a.ctor_index,
                        a.product_rep,
                        a.field_count,
                        a.inr_depth,
                        a.wraps_inl,
                    )
                })
                .collect::<R<Vec<_>>>()?
        };
        Ok(a(vec![node(
            "match",
            vec![("scrutinees", a(vec![scrutinee])), ("arms", a(arms))],
        )]))
    }
}

// The same constructor tree is a pattern in one direction and a value in the other.
#[derive(Clone)]
pub(super) struct Term<'db> {
    pub(super) ty: Ty<'db>,
    pub(super) kind: TermKind<'db>,
}

#[derive(Clone)]
pub(super) enum TermKind<'db> {
    Field(usize),
    /// A value already written (a value, never a pattern).
    Value(SailJson),
    Adt(DefId<'db>, usize, Vec<Term<'db>>),
    Builtin(&'static str, Vec<Term<'db>>),
}

impl<'db> Term<'db> {
    fn builtin(name: &'static str, ty: Ty<'db>, args: Vec<Self>) -> Self {
        Self {
            ty,
            kind: TermKind::Builtin(name, args),
        }
    }

    pub(super) fn product(db: &'db dyn Db, fields: Vec<Self>) -> Self {
        let mut fields = fields.into_iter().rev();
        let Some(last) = fields.next() else {
            return Self::builtin("unit", Ty::unit(db), vec![]);
        };
        fields.fold(last, |tail, head| {
            let ty = Ty::named(
                db,
                TyCtor::Builtin(BuiltinTyCtor::Pair),
                vec![head.ty, tail.ty],
            );
            Self::builtin("pair", ty, vec![head, tail])
        })
    }

    pub(super) fn wrap_sum(
        mut self,
        db: &'db dyn Db,
        mut rep: Ty<'db>,
        depth: u32,
        wraps_inl: bool,
    ) -> R<Self> {
        let mut rights = Vec::new();
        for _ in 0..depth {
            let TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Sum),
                args,
            } = rep.kind(db)
            else {
                return refuse("a Generic sum inconsistent with its constructor path");
            };
            rights.push(rep);
            rep = args[1];
        }
        if wraps_inl {
            self = Self::builtin("inl", rep, vec![self]);
        }
        Ok(rights
            .into_iter()
            .rev()
            .fold(self, |term, ty| Self::builtin("inr", ty, vec![term])))
    }

    pub(super) fn write(&self, w: &Writer<'db>, pattern: bool) -> R<SailJson> {
        let ty = w.ty(self.ty)?;
        let (kind, mut members, children) = match &self.kind {
            TermKind::Field(id) => {
                return Ok(node(
                    if pattern { "var" } else { "local" },
                    vec![("local", n(*id)), ("name", s(format!("f{id}"))), ("ty", ty)],
                ));
            }
            TermKind::Value(value) => {
                if pattern {
                    return refuse("a written value as a pattern");
                }
                return Ok(value.clone());
            }
            TermKind::Adt(adt, index, children) => {
                let ctor = &w.driver.adts[adt].adt.ctors(w.db())[*index];
                (
                    "ctor",
                    vec![
                        ("adt", s(w.def_name(*adt))),
                        ("index", n(*index)),
                        ("name", s(ident_text(w.db(), &ctor.name))),
                    ],
                    children,
                )
            }
            TermKind::Builtin(name, children) => {
                ("builtinCtor", vec![("name", s(*name))], children)
            }
        };
        let args = a(children
            .iter()
            .map(|term| term.write(w, pattern))
            .collect::<R<_>>()?);
        if pattern || children.is_empty() {
            if pattern {
                members.push(("args", args));
            }
            members.push(("ty", ty));
            return Ok(node(kind, members));
        }
        let params = children.iter().map(|term| term.ty).collect();
        members.push(("ty", w.ty(Ty::function(w.db(), params, self.ty))?));
        Ok(node(
            "call",
            vec![("callee", node(kind, members)), ("args", args), ("ty", ty)],
        ))
    }
}
