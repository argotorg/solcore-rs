//! Write the solver's declaration-side clauses of an ADT whose methods delegate
//! through the ADT's `Generic` representation: the storage clauses of a module
//! that imports `std.StorageGeneric` (`StorageSize`, `CanStore` and `CanWrite`,
//! as `specialize/derived_storage.rs` builds them), and the ABI clauses
//! `ABIAttribs`, `ABIEncode` and `ABIDecode` of a one-constructor ADT (as
//! `specialize/derived_abi.rs` builds them), whose layout is its
//! representation's `ABITuple`. Each is an impl under the clause's binders.
use super::*;

/// The ADT of a derived storage clause.
fn storage_adt<'db>(kind: &DerivedClauseKind<'db>) -> Option<DefId<'db>> {
    match kind {
        DerivedClauseKind::StorageSize { adt }
        | DerivedClauseKind::CanStore { adt, .. }
        | DerivedClauseKind::CanWrite { adt, .. } => Some(*adt),
        _ => None,
    }
}

/// The ADT of a derived ABI clause the writer delegates through `Generic`.
pub(super) fn abi_adt<'db>(kind: &DerivedClauseKind<'db>) -> Option<DefId<'db>> {
    match kind {
        DerivedClauseKind::AbiAttribs { adt }
        | DerivedClauseKind::AbiEncode { adt }
        | DerivedClauseKind::AbiDecode { adt, .. } => Some(*adt),
        _ => None,
    }
}

/// A method of a derived impl at the impl's head.
pub(super) struct Method<'db> {
    pub(super) name: String,
    pub(super) params: Vec<(String, Ty<'db>)>,
    pub(super) ret: Ty<'db>,
    /// The method's own assumptions, after the impl's.
    pub(super) own: Vec<Pred<'db>>,
}

/// What a derived body delegates through.
pub(super) struct Delegation<'db> {
    /// The trait environment of the ADT's module, with the function's assumptions.
    pub(super) env: hir_ty::TraitEnvId<'db>,
    /// The function's assumptions: the impl's, then the method's own.
    pub(super) givens: Vec<Pred<'db>>,
    pub(super) class: DefId<'db>,
    pub(super) main: Ty<'db>,
    pub(super) rep: Ty<'db>,
    /// The type the codec delegates to: `ABITuple<rep>` for an ABI clause,
    /// `rep` for a storage clause.
    pub(super) wire: Ty<'db>,
    pub(super) generic: Pred<'db>,
    pub(super) adt: DefId<'db>,
}

impl<'db> Writer<'db> {
    fn derived_storage_name(&self, adt: DefId<'db>, kind: &DerivedClauseKind<'db>) -> String {
        format!("{}.impl#{}", self.def_name(adt), derived_kind(kind))
    }

    /// The ADT of a clause written as an impl: a storage clause, or an ABI
    /// clause whose bodies delegate through `Generic` alone, or one of the
    /// variant codec (`derived_abi_variants.rs`) of a kind it writes.
    fn delegated_adt(&self, kind: &DerivedClauseKind<'db>) -> Option<DefId<'db>> {
        if let Some(adt) = storage_adt(kind) {
            return Some(adt);
        }
        let adt = abi_adt(kind)?;
        (!self.abi_variant(adt) || self.variant_written(kind)).then_some(adt)
    }

    /// Evidence by a derived storage clause names the ADT's impl, with the
    /// ADT's type arguments; `None` for other derived evidence.
    pub(super) fn derived_storage_evidence(
        &self,
        kind: &DerivedClauseKind<'db>,
        pred: Pred<'db>,
        sub: impl FnOnce() -> R<SailJson>,
    ) -> Option<R<SailJson>> {
        let adt = self.delegated_adt(kind)?;
        let db = self.db();
        let (subject, extra) = match (kind, pred.kind(db)) {
            (
                DerivedClauseKind::StorageSize { .. }
                | DerivedClauseKind::AbiAttribs { .. }
                | DerivedClauseKind::AbiEncode { .. },
                PredKind::InClass { main, .. },
            ) => (Some(*main), None),
            // ABIDecode<ABIDecoder<X, r>, X>: the reader is the impl's last binder.
            (DerivedClauseKind::AbiDecode { .. }, PredKind::InClass { main, args, .. }) => {
                let reader = match main.kind(db) {
                    TyKind::Named { args, .. } => args.get(1).copied(),
                    _ => None,
                };
                (args.first().copied(), reader)
            }
            (_, PredKind::InClass { args, .. }) => (args.first().copied(), None),
            _ => (None, None),
        };
        if matches!(kind, DerivedClauseKind::AbiDecode { .. }) && extra.is_none() {
            return Some(refuse("a derived ABIDecode proof without its reader"));
        }
        Some(match subject.map(|ty| ty.kind(db)) {
            Some(TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            }) if user.def == adt => (|| {
                let mut ty_args = args.clone();
                ty_args.extend(extra);
                Ok(o(vec![
                    ("impl", s(self.derived_storage_name(adt, kind))),
                    ("tyArgs", self.tys(&ty_args)?),
                    ("sub", sub()?),
                ]))
            })(),
            _ => refuse("a derived proof without its ADT"),
        })
    }

    pub(super) fn derived_storage_instances(&self, module: Module<'db>, sections: &mut Sections) {
        let db = self.db();
        let module_env = self.driver.module_trait_envs[&module.def_id_value(db)];
        let clauses = module_env.clauses(db);
        for clause in &clauses {
            let hir_ty::ClauseOrigin::Derived(kind) = clause.origin else {
                continue;
            };
            let Some(adt) = self.delegated_adt(&kind) else {
                continue;
            };
            if adt.file(db) != module.def_id_value(db).file(db) {
                continue;
            }
            let info = &self.driver.adts[&adt];
            let name = self.derived_storage_name(adt, &kind);
            let vars = type_var_bindings(adt, info.adt.ty_param_elems(db));
            let mut type_params = self.type_var_names(&vars);
            // ABIDecode's reader is a binder after the ADT's.
            if let SailJson::Arr(names) = &mut type_params
                && (clause.binder_count as usize) == names.len() + 1
            {
                names.push(s("reader"));
            }
            let origin = o(vec![(
                "generated",
                o(vec![
                    ("kind", s(format!("Derived{}", derived_kind(&kind)))),
                    ("from", s(self.def_name(adt))),
                ]),
            )]);
            // The ADT's derived Generic clause gives its representation.
            let generic = clauses.iter().find_map(|other| match other.origin {
                hir_ty::ClauseOrigin::Derived(DerivedClauseKind::Generic { adt: of })
                    if of == adt =>
                {
                    Some(other.head)
                }
                _ => None,
            });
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
                    let generic = generic.ok_or("a derived storage impl without its Generic")?;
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
                    let PredKind::InClass {
                        class: ClassId::User(class),
                        main,
                        ..
                    } = clause.head.kind(db)
                    else {
                        return refuse("a derived storage impl whose head is not a trait's");
                    };
                    let PredKind::InClass { args, .. } = generic.kind(db) else {
                        return refuse("a derived Generic whose head is not a trait's");
                    };
                    let [rep] = args.as_slice() else {
                        return refuse("a derived Generic without one representation");
                    };
                    // Without std's `ABITuple` an ABI clause keeps the bare representation.
                    let wire = abi_adt(&kind)
                        .and_then(|_| hir_ty::derived_abi_tuple_ty(db, *rep))
                        .unwrap_or(*rep);
                    let delegation = Delegation {
                        env: trait_env_with_givens(db, module_env, givens.clone()),
                        givens,
                        class: *class,
                        main: *main,
                        rep: *rep,
                        wire,
                        generic,
                        adt,
                    };
                    if abi_adt(&kind).is_some() && self.abi_variant(adt) {
                        self.derived_variant_body(&delegation, &kind, method)
                    } else {
                        self.derived_storage_body(&delegation, method)
                    }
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

    /// The methods of the head's trait at the head, in the trait's order (also
    /// the derived `MethodFields` impl's).
    pub(super) fn derived_storage_methods(&self, head: Pred<'db>) -> R<Vec<Method<'db>>> {
        let db = self.db();
        let PredKind::InClass {
            class: ClassId::User(class),
            main,
            args,
        } = head.kind(db)
        else {
            return refuse("a derived storage impl whose head is not a trait's");
        };
        let info = self
            .driver
            .classes
            .get(class)
            .ok_or("a trait that is not indexed")?;
        if !hir_ty::solver::declared_superclass_predicates(db, head)
            .ok_or("a superclass without its trait declaration")?
            .is_empty()
        {
            return refuse("a derived storage impl whose trait has superclasses");
        }
        let resolution = self
            .driver
            .try_module_resolution(info.module)
            .ok_or("a module without name resolution")?;
        let mut normalizer = AliasNormalizer::new(db, info.module, &resolution.item_resolutions);
        let class_vars = type_var_bindings(*class, info.class.type_var_elems(db)).len();
        let mut methods = Vec::new();
        for sig in info.class.methods(db) {
            let type_vars = hir_ty::class_method_type_vars(db, info.class, sig);
            if type_vars.len() != class_vars {
                return refuse("a derived storage method with type parameters of its own");
            }
            let lowerer = TypeLowering::from_item_resolutions(
                db,
                &resolution.item_resolutions,
                BinderEnv::from_type_vars(&type_vars),
            );
            let scheme = normalizer.normalize_scheme(lowerer.lower_class_method(info.class, sig));
            let body = scheme.body(db);
            let Some((own_class, own)) = body.preds(db).split_first() else {
                return refuse("a method without its trait's assumption");
            };
            let PredKind::InClass {
                main: pattern,
                args: patterns,
                ..
            } = own_class.kind(db)
            else {
                return refuse("a method whose trait's assumption is not a trait's");
            };
            let mut subst = TySubst::default();
            if patterns.len() != args.len()
                || !subst.match_ty(db, *pattern, *main)
                || !patterns
                    .iter()
                    .zip(args)
                    .all(|(pattern, arg)| subst.match_ty(db, *pattern, *arg))
            {
                return refuse("a derived storage head that is not an instance of its trait");
            }
            let TyKind::Function { params, ret } = subst.apply_ty(db, body.ty(db)).kind(db).clone()
            else {
                return refuse("a method whose type is not a function's");
            };
            let names = param_names(db, sig.params.atom());
            if names.len() != params.len() {
                return refuse("a method whose parameters are not named");
            }
            methods.push(Method {
                name: ident_text(db, &sig.name),
                params: names.into_iter().zip(params).collect(),
                ret,
                own: own.iter().map(|pred| subst.apply_pred(db, *pred)).collect(),
            });
        }
        Ok(methods)
    }

    /// The specializer's delegation: `size` is the representation's; `load` is
    /// `Generic.to` of the representation's; `write` is the representation's
    /// of `Generic.from`. A `store` with a writer premise forwards that writer.
    /// A direct `store` delegates to the representation's `store`.
    fn derived_storage_body(&self, d: &Delegation<'db>, method: &Method<'db>) -> R<SailJson> {
        let db = self.db();
        let evidence = BodyEvidence {
            w: self,
            givens: &d.givens,
            instance: None,
        };
        let param = |index: usize| -> R<SailJson> {
            let (name, ty) = &method.params[index];
            Ok(node(
                "param",
                vec![
                    ("index", n(index)),
                    ("name", s(name)),
                    ("ty", self.ty(*ty)?),
                ],
            ))
        };
        let call = |trait_: DefId<'db>,
                    name: &str,
                    proof: SailJson,
                    args: Vec<(SailJson, Ty<'db>)>,
                    ret: Ty<'db>|
         -> R<SailJson> {
            let (args, params): (Vec<_>, Vec<_>) = args.into_iter().unzip();
            Ok(node(
                "call",
                vec![
                    (
                        "callee",
                        node(
                            "method",
                            vec![
                                ("trait", s(self.def_name(trait_))),
                                ("method", s(name)),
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
        };
        let rep_proof = |main: Ty<'db>, args: Vec<Ty<'db>>| -> R<SailJson> {
            let goal = Pred::in_class(db, ClassId::User(d.class), main, args);
            evidence.evidence(&self.solve(d.env, goal)?)
        };
        let generic_proof = || -> R<SailJson> {
            self.generic_evidence(d.adt, d.generic)
                .unwrap_or_else(|| refuse("a derived storage impl without its Generic"))
        };
        let PredKind::InClass {
            class: ClassId::User(generic),
            ..
        } = d.generic.kind(db)
        else {
            return refuse("a derived Generic whose head is not a trait's");
        };
        let ret = |value: SailJson| node("return", vec![("value", value)]);

        if matches!(method.name.as_str(), "size" | "headSize" | "isStatic") {
            // size(x: Proxy<T>) = StorageSize.size(Proxy<rep>), and the same for
            // ABIAttribs' headSize and isStatic at Proxy<ABITuple<rep>>.
            let [(_, proxy)] = method.params.as_slice() else {
                return refuse("a derived size without its proxy");
            };
            let TyKind::Named {
                ctor: proxy_ctor @ TyCtor::User(proxy_adt),
                ..
            } = proxy.kind(db)
            else {
                return refuse("a derived size whose proxy is not a type of the program");
            };
            let proxy_rep = Ty::named(db, *proxy_ctor, vec![d.wire]);
            let value = self.ctor_node(proxy_adt.def, 0, self.ty(proxy_rep)?);
            let size = call(
                d.class,
                &method.name,
                rep_proof(d.wire, vec![])?,
                vec![(value, proxy_rep)],
                method.ret,
            )?;
            return Ok(a(vec![ret(size)]));
        }

        if method.name == "store" && !method.own.is_empty() {
            // store(r, v) = CanWrite.write(r, v), by the caller's writer.
            let [writer] = method.own.as_slice() else {
                return refuse("a derived store without its writer");
            };
            let PredKind::InClass {
                class: ClassId::User(writer_class),
                ..
            } = writer.kind(db)
            else {
                return refuse("a derived store whose writer is not a trait's");
            };
            let args = (0..method.params.len())
                .map(|index| Ok((param(index)?, method.params[index].1)))
                .collect::<R<Vec<_>>>()?;
            let proof = o(vec![("given", n(d.givens.len() - 1))]);
            let write = call(*writer_class, "write", proof, args, method.ret)?;
            return Ok(a(vec![ret(write)]));
        }

        if method.name == "encodeInto" {
            // encodeInto(x, b, o, t) =
            //   ABIEncode.encodeInto(ABITuple(Generic.from(x)), b, o, t)
            let TyKind::Named {
                ctor: TyCtor::User(tuple),
                ..
            } = d.wire.kind(db)
            else {
                return refuse("a derived encoder whose tuple is not a type of the program");
            };
            let [(_, value), ..] = method.params.as_slice() else {
                return refuse("a derived encoder without its value");
            };
            let from = call(
                *generic,
                "from",
                generic_proof()?,
                vec![(param(0)?, *value)],
                d.rep,
            )?;
            let framed = node(
                "call",
                vec![
                    (
                        "callee",
                        self.ctor_node(
                            tuple.def,
                            0,
                            self.ty(Ty::function(db, vec![d.rep], d.wire))?,
                        ),
                    ),
                    ("args", a(vec![from])),
                    ("ty", self.ty(d.wire)?),
                ],
            );
            let mut args = vec![(framed, d.wire)];
            for index in 1..method.params.len() {
                args.push((param(index)?, method.params[index].1));
            }
            let encoded = call(
                d.class,
                "encodeInto",
                rep_proof(d.wire, vec![])?,
                args,
                method.ret,
            )?;
            return Ok(a(vec![ret(encoded)]));
        }

        if method.name == "decode" {
            // decode(ptr, h) = match ptr { ABIDecoder(rdr) =>
            //   return Generic.to(ABIDecode.decode(ABIDecoder<ABITuple<rep>, r>(rdr), h)) }
            let TyKind::Named {
                ctor: decoder_ctor @ TyCtor::User(decoder_adt),
                args: decoder_args,
            } = d.main.kind(db)
            else {
                return refuse("a derived decode whose decoder is not a type of the program");
            };
            let ([(_, decoder), (_, head)], [decoded, reader]) =
                (method.params.as_slice(), decoder_args.as_slice())
            else {
                return refuse("a derived decode without its decoder and head offset");
            };
            let rep_decoder = Ty::named(db, *decoder_ctor, vec![d.wire, *reader]);
            let rdr = |pattern: bool| -> R<SailJson> {
                Ok(node(
                    if pattern { "var" } else { "local" },
                    vec![
                        ("local", n(0)),
                        ("name", s("rdr")),
                        ("ty", self.ty(*reader)?),
                    ],
                ))
            };
            let SailJson::Obj(mut pat) = self.ctor_node(decoder_adt.def, 0, self.ty(*decoder)?)
            else {
                unreachable!("a constructor is written as an object");
            };
            pat.insert(pat.len() - 1, ("args".to_owned(), a(vec![rdr(true)?])));
            let rep_ptr = node(
                "call",
                vec![
                    (
                        "callee",
                        self.ctor_node(
                            decoder_adt.def,
                            0,
                            self.ty(Ty::function(db, vec![*reader], rep_decoder))?,
                        ),
                    ),
                    ("args", a(vec![rdr(false)?])),
                    ("ty", self.ty(rep_decoder)?),
                ],
            );
            let decoded_rep = call(
                d.class,
                "decode",
                rep_proof(rep_decoder, vec![d.rep])?,
                vec![(rep_ptr, rep_decoder), (param(1)?, *head)],
                d.rep,
            )?;
            let result = call(
                *generic,
                "to",
                generic_proof()?,
                vec![(decoded_rep, d.rep)],
                *decoded,
            )?;
            return Ok(a(vec![node(
                "match",
                vec![
                    ("scrutinees", a(vec![param(0)?])),
                    (
                        "arms",
                        a(vec![o(vec![
                            ("pats", a(vec![SailJson::Obj(pat)])),
                            ("body", a(vec![ret(result)])),
                        ])]),
                    ),
                ],
            )]));
        }

        // The handle changes from storage<T> to storage<rep> at the same slot.
        let TyKind::Named {
            ctor: storage_ctor @ TyCtor::User(storage_adt),
            args: handle_args,
        } = d.main.kind(db)
        else {
            return refuse("a derived storage head whose handle is not a type of the program");
        };
        let ([(_, handle), ..], [stored]) = (method.params.as_slice(), handle_args.as_slice())
        else {
            return refuse("a derived storage method without its handle");
        };
        let rep_handle = Ty::named(db, *storage_ctor, vec![d.rep]);
        let word = Ty::word(db);
        let slot = |pattern: bool| -> R<SailJson> {
            Ok(node(
                if pattern { "var" } else { "local" },
                vec![("local", n(0)), ("name", s("slot")), ("ty", self.ty(word)?)],
            ))
        };
        let SailJson::Obj(mut pat) = self.ctor_node(storage_adt.def, 0, self.ty(*handle)?) else {
            unreachable!("a constructor is written as an object");
        };
        pat.insert(pat.len() - 1, ("args".to_owned(), a(vec![slot(true)?])));
        let rep_slot = node(
            "call",
            vec![
                (
                    "callee",
                    self.ctor_node(
                        storage_adt.def,
                        0,
                        self.ty(Ty::function(db, vec![word], rep_handle))?,
                    ),
                ),
                ("args", a(vec![slot(false)?])),
                ("ty", self.ty(rep_handle)?),
            ],
        );
        let result = match method.name.as_str() {
            "load" => {
                // load(r) = Generic.to(CanStore.load(storage<rep>(slot)))
                let loaded = call(
                    d.class,
                    "load",
                    rep_proof(rep_handle, vec![d.rep])?,
                    vec![(rep_slot, rep_handle)],
                    d.rep,
                )?;
                call(
                    *generic,
                    "to",
                    generic_proof()?,
                    vec![(loaded, d.rep)],
                    *stored,
                )?
            }
            "write" | "store" => {
                // Both direct operations use the same slot and representation.
                let [_, (_, value)] = method.params.as_slice() else {
                    return refuse("a derived write without its value");
                };
                let from = call(
                    *generic,
                    "from",
                    generic_proof()?,
                    vec![(param(1)?, *value)],
                    d.rep,
                )?;
                call(
                    d.class,
                    &method.name,
                    rep_proof(rep_handle, vec![d.rep])?,
                    vec![(rep_slot, rep_handle), (from, d.rep)],
                    method.ret,
                )?
            }
            other => return refuse(format!("the derived storage method {other}")),
        };
        Ok(a(vec![node(
            "match",
            vec![
                ("scrutinees", a(vec![param(0)?])),
                (
                    "arms",
                    a(vec![o(vec![
                        ("pats", a(vec![SailJson::Obj(pat)])),
                        ("body", a(vec![ret(result)])),
                    ])]),
                ),
            ],
        )]))
    }
}
