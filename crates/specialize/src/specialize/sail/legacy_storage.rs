//! The legacy Hull path gives each field one ordinal slot. Its primitive
//! operations can be written as ordinary functions containing assembly.
use super::*;

impl<'db> Writer<'db> {
    // Source assembly admits word locals. Cross unary nominal wrappers with
    // their actual constructors and projections on the source side of assembly.
    fn legacy_word_wrappers(&self, mut ty: Ty<'db>) -> R<Vec<(DefId<'db>, Ty<'db>, Ty<'db>)>> {
        let db = self.db();
        let mut wrappers = Vec::new();
        while ty != Ty::word(db) {
            let TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } = ty.kind(db)
            else {
                return refuse("a legacy field without a unary word representation");
            };
            let info = self
                .driver
                .adts
                .get(&user.def)
                .ok_or("a legacy field type that is not indexed")?;
            let plan = derived_generic_plan(db, info.module, info.adt)
                .ok_or("a legacy field without a representation")?;
            if !matches!(plan.from_arms.as_slice(), [arm] if arm.field_count == 1)
                || wrappers.iter().any(|(_, outer, _)| *outer == ty)
                || ty_node_budget_exceeded(db, ty, self.driver.options.max_type_nodes)
            {
                return refuse("a legacy field without a unary word representation");
            }
            let inner = TySubst::from_args(args.clone()).apply_ty(db, plan.rep);
            wrappers.push((user.def, ty, inner));
            ty = inner;
        }
        Ok(wrappers)
    }

    pub(super) fn legacy_field_ref(&self, slot: usize) -> R<(SailJson, SailJson)> {
        let word = self.ty(Ty::word(self.db()))?;
        let value = node(
            "lit",
            vec![("int", s(slot.to_string())), ("ty", word.clone())],
        );
        Ok((word, a(vec![node("return", vec![("value", value)])])))
    }

    fn legacy_accessor(
        &self,
        name: &str,
        field: Ty<'db>,
        read: bool,
        mapping: bool,
    ) -> R<SailJson> {
        let db = self.db();
        let word = self.ty(Ty::word(db))?;
        let field_ty = self.ty(field)?;
        let unit = self.ty(Ty::unit(db))?;
        let param = |index, name| node("param", vec![("index", n(index)), ("name", s(name))]);
        let op = |name, args| {
            node(
                "call",
                vec![("name", o(vec![("opcode", s(name))])), ("args", a(args))],
            )
        };
        let expr = |e| node("expr", vec![("e", e)]);

        let (suffix, kind) = if read {
            ("load", "LegacyFieldLoad")
        } else {
            ("store", "LegacyFieldStore")
        };
        let mut params = vec![o(vec![
            ("name", s("slot")),
            ("ty", word.clone()),
            ("comptime", SailJson::Bool(false)),
        ])];
        let wrappers = if mapping {
            Vec::new()
        } else {
            self.legacy_word_wrappers(field)?
        };
        let raw = || {
            node(
                "local",
                vec![("local", n(0)), ("name", s("raw")), ("ty", word.clone())],
            )
        };
        let mut stmts = vec![];
        if read && !mapping {
            stmts.push(node(
                "let",
                vec![
                    ("local", n(0)),
                    ("name", s("raw")),
                    ("ty", word.clone()),
                    ("comptime", SailJson::Bool(false)),
                ],
            ));
        } else if !read {
            params.push(o(vec![
                ("name", s("value")),
                ("ty", field_ty.clone()),
                ("comptime", SailJson::Bool(false)),
            ]));
        }
        let mut stored = param(1, "value");
        if !read && !wrappers.is_empty() {
            let mut value = node(
                "param",
                vec![
                    ("index", n(1)),
                    ("name", s("value")),
                    ("ty", field_ty.clone()),
                ],
            );
            for &(adt, _, inner) in &wrappers {
                value = node(
                    "project",
                    vec![
                        ("base", value),
                        ("adt", s(self.def_name(adt))),
                        ("ctor", n(0)),
                        ("field", n(0)),
                        ("ty", self.ty(inner)?),
                    ],
                );
            }
            stmts.push(node(
                "let",
                vec![
                    ("local", n(0)),
                    ("name", s("raw")),
                    ("ty", word.clone()),
                    ("init", value),
                    ("comptime", SailJson::Bool(false)),
                ],
            ));
            stored = node("local", vec![("local", n(0)), ("name", s("raw"))]);
        }
        let yul = if mapping {
            // The legacy whole-mapping operation in Hull reverts with Unimplemented().
            let lit = |v: usize| node("lit", vec![("int", s(v.to_string()))]);
            vec![
                expr(op("mstore", vec![lit(0), lit(0x6e128399)])),
                expr(op("revert", vec![lit(28), lit(4)])),
            ]
        } else if read {
            vec![node(
                "assign",
                vec![
                    (
                        "names",
                        a(vec![o(vec![("local", n(0)), ("name", s("raw"))])]),
                    ),
                    ("value", op("sload", vec![param(0, "slot")])),
                ],
            )]
        } else {
            vec![expr(op("sstore", vec![param(0, "slot"), stored]))]
        };
        stmts.push(node("assembly", vec![("body", a(yul))]));
        if read && !mapping {
            let mut value = raw();
            for &(adt, outer, inner) in wrappers.iter().rev() {
                let ctor = self.ctor_node(adt, 0, self.ty(Ty::function(db, vec![inner], outer))?);
                value = node(
                    "call",
                    vec![
                        ("callee", ctor),
                        ("args", a(vec![value])),
                        ("ty", self.ty(outer)?),
                    ],
                );
            }
            stmts.push(node("return", vec![("value", value)]));
        }
        Ok(o(vec![
            ("name", s(format!("{name}.{suffix}"))),
            (
                "origin",
                o(vec![(
                    "generated",
                    o(vec![("kind", s(kind)), ("from", s(name))]),
                )]),
            ),
            ("typeParams", a(vec![])),
            ("preds", a(vec![])),
            ("params", a(params)),
            ("ret", if read { field_ty } else { unit }),
            ("body", a(stmts)),
        ]))
    }
}

impl<'db> BodyWriter<'_, 'db> {
    pub(super) fn legacy_field_call(
        &mut self,
        field: hir_nameres::FieldId<'db>,
        value: Option<SailJson>,
    ) -> R<(String, SailJson)> {
        let db = self.db();
        let (module, contract) = self.w.contract_of(field.contract)?;
        let i = field.index.as_usize();
        let field_ty = self.w.field_tys(module, contract)?[i];
        let decl = &contract.fields(db)[i];
        let written = decl.ty().kind(db);
        let mapping = matches!(written,hir::ast::ty::TypeRefKind::Named {name,args,..}
            if name.atom().text(db) == "mapping" && args.atom().len() == 2)
            || matches!(field_ty.kind(db),TyKind::Named {ctor:TyCtor::User(user), ..} if is_canonical_std_def_named(db,user.def,"mapping"));
        let name = ident_text(db, decl.name());
        let prefix = format!("{}.{name}", self.w.def_name(field.contract));
        let word = Ty::word(db);
        let function = |name: String, params, ret| -> R<SailJson> {
            Ok(node(
                "fn",
                vec![
                    ("name", s(name)),
                    ("tyArgs", a(vec![])),
                    ("evidence", a(vec![])),
                    ("ty", self.fn_ty(params, ret)?),
                ],
            ))
        };
        let slot = self.applied(
            function(format!("{prefix}.ref"), vec![], word)?,
            vec![],
            word,
        )?;
        let read = value.is_none();
        let (suffix, types, args, ret) = match value {
            Some(rhs) => ("store", vec![word, field_ty], vec![slot, rhs], Ty::unit(db)),
            None => ("load", vec![word], vec![slot], field_ty),
        };
        let full_name = format!("{prefix}.{suffix}");
        let callee = function(full_name.clone(), types, ret)?;
        if !self.w.accessors.contains_key(&full_name) && !self.accessors.contains_key(&full_name) {
            self.accessors.insert(
                full_name,
                self.w.legacy_accessor(&prefix, field_ty, read, mapping)?,
            );
        }
        Ok((name, self.applied(callee, args, ret)?))
    }
}
