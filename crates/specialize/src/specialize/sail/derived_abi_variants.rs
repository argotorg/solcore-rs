//! Write the bodies of the solver's derived ABI clauses of an ADT with the
//! variant codec (two or more constructors, std's `ABIEncode` loaded), as the
//! specializer builds them (`specialize/derived_abi.rs`,
//! `build_variant_abi_function`). A constructor's payload is its field product
//! `rep_i` (`derived_generic_plan`'s arms):
//! - `isStatic` is `and` of the payloads', and `headSize` is `32 +` the widest
//!   payload head when static, else 32.
//! - `encodeInto` matches the constructor and calls std's `encodeVariant` with
//!   its tag `keccakLit("C(" + sigStr(@rep) + ")")` and its fields' product.
//! - `decode` reads the tag at std's `abiSumReader`, and for the constructor
//!   whose tag it is, `Generic.to` of the payload decoded at 32 in its place of
//!   the representation's sum; another tag is `absurd()`.
use super::{
    derived_storage::{Delegation, Method},
    generic::{Term, TermKind},
    *,
};

impl<'db> Writer<'db> {
    /// Whether the ADT has the variant codec: it has several constructors and
    /// its module has a derived `ABIEncode` clause of it.
    pub(super) fn abi_variant(&self, adt: DefId<'db>) -> bool {
        let db = self.db();
        let Some(info) = self.driver.adts.get(&adt) else {
            return false;
        };
        if info.adt.ctors(db).len() < 2 {
            return false;
        }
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
        matches!(
            kind,
            DerivedClauseKind::AbiAttribs { .. }
                | DerivedClauseKind::AbiEncode { .. }
                | DerivedClauseKind::AbiDecode { .. }
        )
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

    /// A string literal, by the builtin `Str` of `string`.
    fn string_lit(&self, value: &str, string: Ty<'db>) -> R<SailJson> {
        let ty = self.ty(string)?;
        Ok(node(
            "str",
            vec![
                ("value", s(value)),
                (
                    "via",
                    o(vec![(
                        "builtin",
                        o(vec![
                            ("trait", o(vec![("builtin", s("Str"))])),
                            ("main", ty.clone()),
                            ("args", a(vec![])),
                        ]),
                    )]),
                ),
                ("ty", ty),
            ],
        ))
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
        // A constructor's tag: keccakLit("C(" + sigStr(@rep) + ")").
        let tag = |ctor: &str, rep: Ty<'db>| -> R<SailJson> {
            let sig = self.variant_std_class("dispatch", "SigString")?;
            let (_, string) = self.std_adt_ty("string", vec![])?;
            let value = self.ctor_node(proxy, 0, self.ty(proxy_of(rep))?);
            let spelled = self.variant_method_call(
                sig,
                "sigStr",
                proof(sig, rep, vec![])?,
                vec![(value, proxy_of(rep))],
                string,
            )?;
            let concat = |lhs: SailJson, rhs: SailJson| -> R<SailJson> {
                self.variant_method_call(
                    add,
                    "add",
                    proof(add, string, vec![])?,
                    vec![(lhs, string), (rhs, string)],
                    string,
                )
            };
            let text = concat(
                concat(self.string_lit(&format!("{ctor}("), string)?, spelled)?,
                self.string_lit(")", string)?,
            )?;
            self.variant_std_call(
                "std",
                "keccakLit",
                vec![(text, Ty::comptime(db, string))],
                word,
                &std_proof,
            )
        };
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
            (DerivedClauseKind::AbiEncode { .. }, "encodeInto") => {
                // match x { C(f…) => return encodeVariant(tag, (f…), isStatic,
                //   innerHead, basePtr, offset, tail) }
                let mut next_local = 0;
                let mut arms = Vec::new();
                for arm in &plan.from_arms {
                    let types = products::product_fields_exact(
                        db,
                        arm.product_rep,
                        arm.field_count as usize,
                    )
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
                    let pattern = Term {
                        ty: d.main,
                        kind: TermKind::Adt(d.adt, arm.ctor_index as usize, fields.clone()),
                    };
                    let payload = Term::product(db, fields).write(self, false)?;
                    let encoded = self.variant_std_call(
                        "ABIGeneric",
                        "encodeVariant",
                        vec![
                            (tag(&arm.ctor_name, arm.product_rep)?, word),
                            (payload, arm.product_rep),
                            (is_static.clone(), boolean),
                            (inner_head.clone(), word),
                            (param(1)?, word),
                            (param(2)?, word),
                            (param(3)?, word),
                        ],
                        word,
                        &std_proof,
                    )?;
                    arms.push(o(vec![
                        ("pats", a(vec![pattern.write(self, true)?])),
                        ("body", a(vec![ret(encoded)])),
                    ]));
                }
                Ok(a(vec![node(
                    "match",
                    vec![("scrutinees", a(vec![param(0)?])), ("arms", a(arms))],
                )]))
            }
            (DerivedClauseKind::AbiDecode { .. }, "decode") => {
                // match ptr { ABIDecoder(rdr) =>
                //   let sumRdr = abiSumReader(rdr, offset, isStatic);
                //   let tag = WordReader.read(sumRdr);
                //   if tag == tag_0 { return Generic.to(inj_0(decode(ABIDecoder<rep_0, r>(sumRdr), 32))) }
                //   else … else { return absurd() } }
                let TyKind::Named {
                    ctor: decoder_ctor @ TyCtor::User(decoder_adt),
                    args: decoder_args,
                } = d.main.kind(db)
                else {
                    return refuse("a derived decode whose decoder is not a type of the program");
                };
                let ([(_, decoder), _], [decoded, reader]) =
                    (method.params.as_slice(), decoder_args.as_slice())
                else {
                    return refuse("a derived decode without its decoder and head offset");
                };
                let local = |index: usize, name: &str, ty: Ty<'db>, pattern: bool| -> R<SailJson> {
                    Ok(node(
                        if pattern { "var" } else { "local" },
                        vec![("local", n(index)), ("name", s(name)), ("ty", self.ty(ty)?)],
                    ))
                };
                let sum_reader = self.variant_std_call(
                    "ABIGeneric",
                    "abiSumReader",
                    vec![
                        (local(0, "rdr", *reader, false)?, *reader),
                        (param(1)?, word),
                        (is_static, boolean),
                    ],
                    *reader,
                    &std_proof,
                )?;
                let word_reader = self.variant_std_class("std", "WordReader")?;
                let read = self.variant_method_call(
                    word_reader,
                    "read",
                    proof(word_reader, *reader, vec![])?,
                    vec![(local(1, "sumRdr", *reader, false)?, *reader)],
                    word,
                )?;
                let generic_proof = self
                    .generic_evidence(d.adt, d.generic)
                    .unwrap_or_else(|| refuse("a variant codec without its Generic"))?;
                let PredKind::InClass {
                    class: ClassId::User(generic),
                    ..
                } = d.generic.kind(db)
                else {
                    return refuse("a derived Generic whose head is not a trait's");
                };
                let eq = self.variant_std_class("std", "Eq")?;
                let mut dispatch = vec![ret(self.variant_std_call(
                    "std",
                    "absurd",
                    vec![],
                    *decoded,
                    &std_proof,
                )?)];
                for arm in plan.from_arms.iter().rev() {
                    let rep = arm.product_rep;
                    let rep_decoder = Ty::named(db, *decoder_ctor, vec![rep, *reader]);
                    let at_sum = node(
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
                            ("args", a(vec![local(1, "sumRdr", *reader, false)?])),
                            ("ty", self.ty(rep_decoder)?),
                        ],
                    );
                    let payload = self.variant_method_call(
                        d.class,
                        "decode",
                        proof(d.class, rep_decoder, vec![rep])?,
                        vec![(at_sum, rep_decoder), (self.word_lit(32)?, word)],
                        rep,
                    )?;
                    let injected = Term {
                        ty: rep,
                        kind: TermKind::Value(payload),
                    }
                    .wrap_sum(db, d.rep, arm.inr_depth, arm.wraps_inl)?
                    .write(self, false)?;
                    let value = self.variant_method_call(
                        *generic,
                        "to",
                        generic_proof.clone(),
                        vec![(injected, d.rep)],
                        *decoded,
                    )?;
                    let cond = self.variant_method_call(
                        eq,
                        "eq",
                        proof(eq, word, vec![])?,
                        vec![
                            (local(2, "tag", word, false)?, word),
                            (tag(&arm.ctor_name, rep)?, word),
                        ],
                        boolean,
                    )?;
                    dispatch = vec![node(
                        "if",
                        vec![
                            ("cond", cond),
                            ("then", a(vec![ret(value)])),
                            ("else", a(dispatch)),
                        ],
                    )];
                }
                let let_local =
                    |index: usize, name: &str, ty: Ty<'db>, init: SailJson| -> R<SailJson> {
                        Ok(node(
                            "let",
                            vec![
                                ("local", n(index)),
                                ("name", s(name)),
                                ("ty", self.ty(ty)?),
                                ("init", init),
                                ("comptime", SailJson::Bool(false)),
                            ],
                        ))
                    };
                let mut body = vec![
                    let_local(1, "sumRdr", *reader, sum_reader)?,
                    let_local(2, "tag", word, read)?,
                ];
                body.extend(dispatch);
                let SailJson::Obj(mut pat) = self.ctor_node(decoder_adt.def, 0, self.ty(*decoder)?)
                else {
                    unreachable!("a constructor is written as an object");
                };
                pat.insert(
                    pat.len() - 1,
                    ("args".to_owned(), a(vec![local(0, "rdr", *reader, true)?])),
                );
                Ok(a(vec![node(
                    "match",
                    vec![
                        ("scrutinees", a(vec![param(0)?])),
                        (
                            "arms",
                            a(vec![o(vec![
                                ("pats", a(vec![SailJson::Obj(pat)])),
                                ("body", a(body)),
                            ])]),
                        ),
                    ],
                )]))
            }
            (_, other) => refuse(format!("the variant codec's method {other}")),
        }
    }
}
