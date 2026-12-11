//! Write the solver's declaration-side `MethodFields` clause of an ADT: the
//! impl `MethodFields<X>` under the ADT's binders, whose one condition is
//! `MethodFields` of the ADT's field shape. Its `methodFields` spells the
//! shape's fields, as the specializer builds it
//! (`specialize/derived_abi.rs`, `build_derived_abi_proxy_function`):
//! `methodFields(p: Proxy<X>) = MethodFields.methodFields(Proxy<shape>)`, by
//! the condition.
use super::{derived_storage::Method, *};

impl<'db> Writer<'db> {
    fn derived_method_fields_name(&self, adt: DefId<'db>) -> String {
        format!("{}.impl#MethodFields", self.def_name(adt))
    }

    /// Evidence by a derived `MethodFields` clause names the ADT's impl, with
    /// the ADT's type arguments; `None` for other derived evidence.
    pub(super) fn derived_method_fields_evidence(
        &self,
        kind: &DerivedClauseKind<'db>,
        pred: Pred<'db>,
        sub: impl FnOnce() -> R<SailJson>,
    ) -> Option<R<SailJson>> {
        let DerivedClauseKind::MethodFields { adt } = kind else {
            return None;
        };
        let db = self.db();
        Some(match pred.kind(db) {
            PredKind::InClass { main, .. } => match main.kind(db) {
                TyKind::Named {
                    ctor: TyCtor::User(user),
                    args,
                } if user.def == *adt => (|| {
                    Ok(o(vec![
                        ("impl", s(self.derived_method_fields_name(*adt))),
                        ("tyArgs", self.tys(args)?),
                        ("sub", sub()?),
                    ]))
                })(),
                _ => refuse("a derived MethodFields proof without its ADT"),
            },
            _ => refuse("a derived MethodFields proof that is not a trait's"),
        })
    }

    pub(super) fn derived_method_fields_instances(
        &self,
        module: Module<'db>,
        sections: &mut Sections,
    ) {
        let db = self.db();
        let module_env = self.driver.module_trait_envs[&module.def_id_value(db)];
        for clause in &module_env.clauses(db) {
            let hir_ty::ClauseOrigin::Derived(DerivedClauseKind::MethodFields { adt }) =
                clause.origin
            else {
                continue;
            };
            if adt.file(db) != module.def_id_value(db).file(db) {
                continue;
            }
            let info = &self.driver.adts[&adt];
            let name = self.derived_method_fields_name(adt);
            let vars = type_var_bindings(adt, info.adt.ty_param_elems(db));
            let type_params = self.type_var_names(&vars);
            let origin = o(vec![(
                "generated",
                o(vec![
                    ("kind", s("DerivedMethodFields")),
                    ("from", s(self.def_name(adt))),
                ]),
            )]);
            let methods = self.derived_storage_methods(clause.head);
            let mut slots = Vec::new();
            for method in methods.iter().flatten() {
                let function = format!("{name}.{}", method.name);
                slots.push(o(vec![
                    ("method", s(&method.name)),
                    ("function", s(&function)),
                ]));
                let mut entry = vec![
                    ("name", s(&function)),
                    ("origin", origin.clone()),
                    ("typeParams", type_params.clone()),
                ];
                let body = (|| {
                    let mut givens = clause.conditions.clone();
                    givens.extend(method.own.iter().copied());
                    entry.push(("preds", self.preds(&givens)?));
                    entry.push((
                        "params",
                        a(method
                            .params
                            .iter()
                            .map(|(name, ty)| {
                                Ok(o(vec![
                                    ("name", s(name)),
                                    ("ty", self.ty(*ty)?),
                                    ("comptime", SailJson::Bool(ty_is_comptime(db, *ty))),
                                ]))
                            })
                            .collect::<R<Vec<_>>>()?),
                    ));
                    entry.push(("ret", self.ty(method.ret)?));
                    self.derived_method_fields_body(clause, method)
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
            let mut entry = vec![("name", s(name)), ("typeParams", type_params)];
            let declaration = (|| {
                methods.as_ref().map_err(Clone::clone)?;
                Ok::<_, Refused>((self.preds(&clause.conditions)?, self.pred(clause.head)?))
            })();
            match declaration {
                Ok((preds, head)) => {
                    entry.extend([("preds", preds), ("head", head), ("supers", a(vec![]))])
                }
                Err(reason) => entry.extend([("preds", a(vec![])), ("refused", s(reason))]),
            }
            entry.extend([
                ("default", SailJson::Bool(false)),
                ("methods", a(slots)),
                ("origin", origin),
            ]);
            sections.impls.push(o(entry));
        }
    }

    /// `return MethodFields.methodFields(Proxy<shape>)`, by the clause's one
    /// condition, `MethodFields<shape>` (`given` 0).
    fn derived_method_fields_body(
        &self,
        clause: &hir_ty::ProgramClause<'db>,
        method: &Method<'db>,
    ) -> R<SailJson> {
        let db = self.db();
        let [condition] = clause.conditions.as_slice() else {
            return refuse("a derived MethodFields without one condition");
        };
        let PredKind::InClass {
            class: ClassId::User(class),
            main: shape,
            ..
        } = condition.kind(db)
        else {
            return refuse("a derived MethodFields whose condition is not a trait's");
        };
        let [(_, proxy)] = method.params.as_slice() else {
            return refuse("a derived methodFields without its proxy");
        };
        let TyKind::Named {
            ctor: proxy_ctor @ TyCtor::User(proxy_adt),
            ..
        } = proxy.kind(db)
        else {
            return refuse("a derived methodFields whose proxy is not a type of the program");
        };
        let proxy_shape = Ty::named(db, *proxy_ctor, vec![*shape]);
        let value = self.ctor_node(proxy_adt.def, 0, self.ty(proxy_shape)?);
        let callee = node(
            "method",
            vec![
                ("trait", s(self.def_name(*class))),
                ("method", s(&method.name)),
                ("evidence", o(vec![("given", n(0))])),
                ("own", a(vec![])),
                (
                    "ty",
                    self.ty(Ty::function(db, vec![proxy_shape], method.ret))?,
                ),
            ],
        );
        let call = node(
            "call",
            vec![
                ("callee", callee),
                ("args", a(vec![value])),
                ("ty", self.ty(method.ret)?),
            ],
        );
        Ok(a(vec![node("return", vec![("value", call)])]))
    }
}
