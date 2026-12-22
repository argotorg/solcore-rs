use super::*;
use num_bigint::BigUint;

impl<'db> InferCtx<'db> {
    pub(super) fn ensure_visible_pattern_coverage(
        &mut self,
        body: FuncBody<'db>,
        scrutinee_exprs: &[Id<Expr<'db>>],
        scrutinees: &[InferTy<'db>],
        arms: &[MatchArm<'db>],
    ) {
        for (index, scrutinee) in scrutinees.iter().enumerate() {
            let Some(ty) = self.partial_data_scrutinee_name(scrutinee.clone()) else {
                continue;
            };
            if arms
                .iter()
                .any(|arm| self.arm_has_catch_all_at(body, arm, index))
            {
                continue;
            }
            self.diagnostics
                .push(TypeckDiagnostic::HiddenConstructorCoverage {
                    span: scrutinee_exprs
                        .get(index)
                        .map(|expr| self.expr_label_span(body, *expr))
                        .unwrap_or_else(|| self.body_label_span(body)),
                    ty,
                });
        }
    }

    fn arm_has_catch_all_at(&self, body: FuncBody<'db>, arm: &MatchArm<'db>, index: usize) -> bool {
        arm.pats.get(index).is_some_and(|pat| {
            matches!(
                body.pats(self.db).get(*pat).kind,
                PatKind::Wildcard | PatKind::Var(_)
            )
        })
    }

    fn partial_data_scrutinee_name(&mut self, ty: InferTy<'db>) -> Option<String> {
        let expanded = self.expand_infer_aliases(ty, &mut FxHashSet::default());
        let InferTy::Named {
            ctor:
                TyCtor::User(crate::UserTyCtor {
                    def,
                    kind: crate::UserTyCtorKind::Adt,
                }),
            ..
        } = self.engine.resolve(expanded)
        else {
            return None;
        };
        let name = def.name(self.db)?;
        self.partial_data
            .iter()
            .any(|(visible_name, _)| {
                visible_name == &name
                    || visible_name
                        .rsplit('.')
                        .next()
                        .is_some_and(|leaf| leaf == name)
            })
            .then_some(name)
    }

    pub(super) fn ensure_match_coverage(
        &mut self,
        body: FuncBody<'db>,
        scrutinee_exprs: &[Id<Expr<'db>>],
        scrutinees: &[InferTy<'db>],
        arms: &[MatchArm<'db>],
    ) {
        if arms.iter().any(|arm| arm.pats.len() != scrutinees.len()) {
            return;
        }
        for (index, scrutinee) in scrutinees.iter().enumerate() {
            if self
                .partial_data_scrutinee_name(scrutinee.clone())
                .is_some()
                && !arms
                    .iter()
                    .any(|arm| self.arm_has_catch_all_at(body, arm, index))
            {
                return;
            }
        }

        let mut tys = Vec::with_capacity(scrutinees.len());
        for scrutinee in scrutinees {
            let ty = self.coverage_ty(scrutinee.clone());
            if matches!(ty, InferTy::Error) {
                return;
            }
            tys.push(ty);
        }

        self.coverage_saw_label = false;
        let mut coverage_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut row = Vec::with_capacity(arm.pats.len());
            for (pat, ty) in arm.pats.iter().zip(tys.iter()) {
                if self.pat_is_poisoned(body, *pat) {
                    return;
                }
                let Some(coverage_pat) = self.coverage_pat(body, *pat, ty.clone()) else {
                    return;
                };
                row.push(coverage_pat);
            }
            coverage_arms.push(if arm.guard.is_some() {
                CoverageArm::with_guard(row, matchcov::Guard::MayFail)
            } else {
                CoverageArm::new(row)
            });
        }

        let Ok(analysis) = matchcov::analyze(self, &tys, &coverage_arms) else {
            return;
        };

        for (arm_index, reachability) in analysis.arms.iter().enumerate() {
            if matches!(
                reachability,
                Reachability::Unreachable(UnreachableReason::Pattern)
            ) && let Some(arm) = arms.get(arm_index)
            {
                self.diagnostics
                    .push(TypeckDiagnostic::UnreachableMatchArm {
                        span: self.label_span(arm.span(self.db)),
                    });
            }
        }

        // A literal label at a type other than `word`, `integer` and uint256
        // stands for `Int.fromInteger` of the literal, whose pattern only the
        // specializer knows: it checks this match's exhaustiveness after the
        // labels are evaluated.
        if let Exhaustiveness::NonExhaustive(witness) = &analysis.exhaustiveness
            && !self.coverage_saw_label
        {
            let span = scrutinee_exprs
                .first()
                .map(|expr| self.expr_label_span(body, *expr))
                .unwrap_or_else(|| self.body_label_span(body));
            self.diagnostics.push(TypeckDiagnostic::NonExhaustiveMatch {
                span,
                missing: self.display_witness_row(witness),
            });
        }
    }

    fn coverage_ty(&mut self, ty: InferTy<'db>) -> InferTy<'db> {
        let ty = self.normalize_aliases(ty);
        let ty = self.expand_infer_aliases(ty, &mut FxHashSet::default());
        match self.engine.resolve(ty) {
            InferTy::Comptime(inner) => self.coverage_ty(*inner),
            ty => ty,
        }
    }

    fn coverage_pat(
        &mut self,
        body: FuncBody<'db>,
        pat_id: Id<Pat<'db>>,
        expected: InferTy<'db>,
    ) -> Option<CoveragePat<'db>> {
        if self.pat_is_poisoned(body, pat_id) {
            return None;
        }
        let kind = body.pats(self.db).get(pat_id).kind.clone();
        match kind {
            PatKind::Wildcard => Some(CoveragePat::Wildcard),
            PatKind::Var(name) => {
                let name = (*name.atom()).text(self.db).to_owned();
                self.coverage_ctor_for_pat(body, pat_id, &name, &[], expected)
                    .map(|(ctor, _)| CoveragePat::constant(CoverageHead::Ctor(ctor)))
                    .or(Some(CoveragePat::Wildcard))
            }
            PatKind::Lit(LitKind::Error) => None,
            PatKind::Lit(lit) => Some(self.coverage_lit_pat(&lit, expected)),
            PatKind::ComptimeLabel { .. } => None,
            PatKind::Tuple { elems } => {
                let expected = self.coverage_ty(expected);
                if let Some(field_tys) =
                    product_elems_for_arity_by(expected.clone(), elems.len(), |ty| {
                        self.coverage_ty(ty)
                    })
                    && field_tys.len() == elems.len()
                {
                    return self.coverage_product_pat(body, &elems, &field_tys);
                }
                let field_tys = match expected {
                    InferTy::Tuple(field_tys) if field_tys.len() == elems.len() => field_tys,
                    InferTy::Named {
                        ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Unit),
                        args,
                    } if args.is_empty() && elems.is_empty() => Vec::new(),
                    _ => return None,
                };
                let mut fields = Vec::with_capacity(elems.len());
                for (elem, field_ty) in elems.into_iter().zip(field_tys) {
                    fields.push(self.coverage_pat(body, elem, field_ty)?);
                }
                let ctor = if fields.is_empty() {
                    CoverageCtor::Builtin(BuiltinCoverageCtor::Unit)
                } else {
                    CoverageCtor::Builtin(BuiltinCoverageCtor::Tuple(fields.len()))
                };
                Some(CoveragePat::constructor(CoverageHead::Ctor(ctor), fields))
            }
            PatKind::Ctor { head, args } => {
                let name = (*head.name().atom()).text(self.db).to_owned();
                let (ctor, field_tys) =
                    self.coverage_ctor_for_pat(body, pat_id, &name, &args, expected)?;
                if field_tys.len() != args.len() {
                    return None;
                }
                let mut fields = Vec::with_capacity(args.len());
                for (arg, field_ty) in args.into_iter().zip(field_tys) {
                    fields.push(self.coverage_pat(body, arg, field_ty)?);
                }
                Some(CoveragePat::constructor(CoverageHead::Ctor(ctor), fields))
            }
            PatKind::Error => None,
        }
    }

    fn coverage_ctor_for_pat(
        &mut self,
        body: FuncBody<'db>,
        pat_id: Id<Pat<'db>>,
        name: &str,
        args: &[Id<Pat<'db>>],
        expected: InferTy<'db>,
    ) -> Option<(CoverageCtor<'db>, Vec<InferTy<'db>>)> {
        let resolution = self
            .pat_resolutions
            .get(&(body, pat_id))
            .cloned()
            .unwrap_or(hir_nameres::Resolution::Err);
        let ctor = match resolution {
            hir_nameres::Resolution::Ctor { ty, index } => self.user_ctor_head(ty, index)?,
            hir_nameres::Resolution::Builtin(hir_nameres::BuiltinKind::Constructor(ctor)) => {
                self.builtin_coverage_ctor_for_expected(ctor, expected.clone())?
            }
            hir_nameres::Resolution::DotCtorDeferred => {
                self.coverage_ctor_by_name_for_expected(name, expected.clone())?
            }
            hir_nameres::Resolution::Err => return None,
            _ if args.is_empty() => return None,
            _ => return None,
        };
        let field_tys = self.field_tys_for_ctor(&ctor, expected)?;
        Some((ctor, field_tys))
    }

    fn finite_constructor_space(&mut self, ty: InferTy<'db>) -> Option<Vec<CoverageCtor<'db>>> {
        match self.coverage_ty(ty) {
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Bool),
                args,
            } if args.is_empty() => Some(vec![
                CoverageCtor::Builtin(BuiltinCoverageCtor::False),
                CoverageCtor::Builtin(BuiltinCoverageCtor::True),
            ]),
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Unit),
                args,
            } if args.is_empty() => Some(vec![CoverageCtor::Builtin(BuiltinCoverageCtor::Unit)]),
            InferTy::Tuple(fields) if fields.is_empty() => {
                Some(vec![CoverageCtor::Builtin(BuiltinCoverageCtor::Unit)])
            }
            InferTy::Tuple(fields) => Some(vec![CoverageCtor::Builtin(
                BuiltinCoverageCtor::Tuple(fields.len()),
            )]),
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Pair),
                args,
            } if args.len() == 2 => Some(vec![CoverageCtor::Builtin(BuiltinCoverageCtor::Pair)]),
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Sum),
                args,
            } if args.len() == 2 => Some(vec![
                CoverageCtor::Builtin(BuiltinCoverageCtor::Inl),
                CoverageCtor::Builtin(BuiltinCoverageCtor::Inr),
            ]),
            InferTy::Named {
                ctor:
                    TyCtor::User(crate::UserTyCtor {
                        def,
                        kind: crate::UserTyCtorKind::Adt,
                    }),
                ..
            } => {
                let ctors = self.user_ctor_heads(def);
                (!ctors.is_empty()).then_some(ctors)
            }
            _ => None,
        }
    }

    fn coverage_ctor_by_name_for_expected(
        &mut self,
        name: &str,
        expected: InferTy<'db>,
    ) -> Option<CoverageCtor<'db>> {
        match self.coverage_ty(expected.clone()) {
            InferTy::Named {
                ctor:
                    TyCtor::User(crate::UserTyCtor {
                        def,
                        kind: crate::UserTyCtorKind::Adt,
                    }),
                ..
            } => {
                let info = self.adt_lookup(def)?;
                let matches = info
                    .adt
                    .ctors(self.db)
                    .iter()
                    .enumerate()
                    .filter(|(_, ctor)| ident_text(self.db, &ctor.name) == name)
                    .map(|(index, _)| CoverageCtor::User {
                        ty: def,
                        index: hir_nameres::CtorIndex::from_usize(index),
                    })
                    .collect::<Vec<_>>();
                match matches.as_slice() {
                    [ctor] => Some(ctor.clone()),
                    _ => None,
                }
            }
            _ => {
                let kind = builtin_ctor_kind_by_name(name)?;
                let hir_nameres::BuiltinKind::Constructor(ctor) = kind else {
                    return None;
                };
                self.builtin_coverage_ctor_for_expected(ctor, expected)
            }
        }
    }

    fn field_tys_for_ctor(
        &mut self,
        ctor: &CoverageCtor<'db>,
        scrutinee: InferTy<'db>,
    ) -> Option<Vec<InferTy<'db>>> {
        let scrutinee = self.coverage_ty(scrutinee);
        match ctor {
            CoverageCtor::Builtin(builtin) => self.builtin_field_tys(*builtin, scrutinee),
            CoverageCtor::User { ty, index, .. } => {
                let scheme = self.lookup_adt_ctor_scheme(*ty, *index)?;
                let instantiated = self.engine.instantiate_scheme(scheme);
                if !instantiated.obligations.is_empty() || !instantiated.equality_errors.is_empty()
                {
                    return None;
                }
                match self.engine.resolve(instantiated.ty) {
                    InferTy::Function { params, ret } => {
                        self.engine.unify(*ret, scrutinee).ok()?;
                        Some(
                            params
                                .into_iter()
                                .map(|param| self.coverage_ty(param))
                                .collect(),
                        )
                    }
                    ty => {
                        self.engine.unify(ty, scrutinee).ok()?;
                        Some(Vec::new())
                    }
                }
            }
        }
    }

    fn builtin_field_tys(
        &mut self,
        ctor: BuiltinCoverageCtor,
        scrutinee: InferTy<'db>,
    ) -> Option<Vec<InferTy<'db>>> {
        match (ctor, self.coverage_ty(scrutinee)) {
            (
                BuiltinCoverageCtor::True | BuiltinCoverageCtor::False,
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Bool),
                    args,
                },
            ) if args.is_empty() => Some(Vec::new()),
            (
                BuiltinCoverageCtor::Unit,
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Unit),
                    args,
                },
            ) if args.is_empty() => Some(Vec::new()),
            (BuiltinCoverageCtor::Unit, InferTy::Tuple(fields)) if fields.is_empty() => {
                Some(Vec::new())
            }
            (BuiltinCoverageCtor::Tuple(len), InferTy::Tuple(fields)) if fields.len() == len => {
                Some(fields)
            }
            (BuiltinCoverageCtor::Tuple(len), ty) => self
                .product_field_tys(ty)
                .filter(|fields| fields.len() == len),
            (
                BuiltinCoverageCtor::Pair,
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Pair),
                    args,
                },
            ) if args.len() == 2 => Some(args),
            (BuiltinCoverageCtor::Pair, InferTy::Tuple(fields)) if fields.len() == 2 => {
                Some(fields)
            }
            (
                BuiltinCoverageCtor::Inl,
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Sum),
                    args,
                },
            ) if args.len() == 2 => Some(vec![args[0].clone()]),
            (
                BuiltinCoverageCtor::Inr,
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Sum),
                    args,
                },
            ) if args.len() == 2 => Some(vec![args[1].clone()]),
            _ => None,
        }
    }

    fn builtin_coverage_ctor(&self, ctor: hir_nameres::BuiltinCtor) -> CoverageCtor<'db> {
        let ctor = match ctor {
            hir_nameres::BuiltinCtor::True => BuiltinCoverageCtor::True,
            hir_nameres::BuiltinCtor::False => BuiltinCoverageCtor::False,
            hir_nameres::BuiltinCtor::Unit => BuiltinCoverageCtor::Unit,
            hir_nameres::BuiltinCtor::Pair => BuiltinCoverageCtor::Pair,
            hir_nameres::BuiltinCtor::Inl => BuiltinCoverageCtor::Inl,
            hir_nameres::BuiltinCtor::Inr => BuiltinCoverageCtor::Inr,
        };
        CoverageCtor::Builtin(ctor)
    }

    fn builtin_coverage_ctor_for_expected(
        &mut self,
        ctor: hir_nameres::BuiltinCtor,
        expected: InferTy<'db>,
    ) -> Option<CoverageCtor<'db>> {
        let canonical = match (ctor, self.coverage_ty(expected.clone())) {
            (hir_nameres::BuiltinCtor::Pair, InferTy::Tuple(fields)) if fields.len() == 2 => {
                CoverageCtor::Builtin(BuiltinCoverageCtor::Tuple(2))
            }
            (hir_nameres::BuiltinCtor::Unit, InferTy::Tuple(fields)) if fields.is_empty() => {
                CoverageCtor::Builtin(BuiltinCoverageCtor::Unit)
            }
            _ => self.builtin_coverage_ctor(ctor),
        };
        self.field_tys_for_ctor(&canonical, expected)
            .map(|_| canonical)
    }

    fn user_ctor_heads(&self, ty: DefId<'db>) -> Vec<CoverageCtor<'db>> {
        let Some(info) = self.adt_lookup(ty) else {
            return Vec::new();
        };
        info.adt
            .ctors(self.db)
            .iter()
            .enumerate()
            .map(|(index, _)| CoverageCtor::User {
                ty,
                index: hir_nameres::CtorIndex::from_usize(index),
            })
            .collect()
    }

    fn user_ctor_head(
        &self,
        ty: DefId<'db>,
        index: hir_nameres::CtorIndex,
    ) -> Option<CoverageCtor<'db>> {
        self.user_ctor_heads(ty)
            .into_iter()
            .find(|ctor| matches!(ctor, CoverageCtor::User { index: ctor_index, .. } if *ctor_index == index))
    }

    fn adt_lookup(&self, def: DefId<'db>) -> Option<AdtLookup<'db>> {
        if let Some(info) = find_adt_info(self.db, self.module, def) {
            return Some(info);
        }
        let entry = self.entry_module?;
        let module = module_for_def(self.db, entry, def)?;
        let hir_module = module_hir(self.db, module)?;
        find_adt_info(self.db, hir_module, def)
    }

    fn display_witness_row(&self, row: &[CoverageWitness<CoverageHead<'db>>]) -> String {
        row.iter()
            .map(|pat| self.display_witness_pat(pat))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn display_witness_pat(&self, pat: &CoverageWitness<CoverageHead<'db>>) -> String {
        match pat {
            CoverageWitness::Wildcard | CoverageWitness::OtherThan { .. } => "_".to_owned(),
            CoverageWitness::Constructor { head, arguments } => {
                let fields = arguments
                    .iter()
                    .map(|field| self.display_witness_pat(field))
                    .collect::<Vec<_>>();
                match head {
                    CoverageHead::Literal(_) => "_".to_owned(),
                    CoverageHead::Ctor(CoverageCtor::User { ty, index }) => {
                        let name = self.display_user_ctor(*ty, *index);
                        self.display_ctor_pat(&name, &fields)
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::True)) => {
                        "true".to_owned()
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::False)) => {
                        "false".to_owned()
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Unit)) => {
                        "()".to_owned()
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Tuple(_))) => {
                        format!("({})", fields.join(", "))
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Pair)) => {
                        self.display_ctor_pat("pair", &fields)
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Inl)) => {
                        self.display_ctor_pat("inl", &fields)
                    }
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Inr)) => {
                        self.display_ctor_pat("inr", &fields)
                    }
                }
            }
        }
    }

    fn display_user_ctor(&self, ty: DefId<'db>, index: hir_nameres::CtorIndex) -> String {
        let ty_name = ty
            .name(self.db)
            .or_else(|| {
                self.adt_lookup(ty)
                    .map(|info| ident_text(self.db, &info.adt.name_elem(self.db)))
            })
            .unwrap_or_else(|| "adt".to_owned());
        let ctor_name = self
            .adt_lookup(ty)
            .and_then(|info| info.adt.ctors(self.db).get(index.as_usize()).cloned())
            .map(|ctor| ident_text(self.db, &ctor.name))
            .unwrap_or_else(|| format!("constructor{}", index.as_u32()));
        format!("{ty_name}.{ctor_name}")
    }

    fn display_ctor_pat(&self, name: &str, fields: &[String]) -> String {
        if fields.is_empty() {
            name.to_owned()
        } else {
            format!("{name}({})", fields.join(", "))
        }
    }

    fn product_field_tys(&mut self, ty: InferTy<'db>) -> Option<Vec<InferTy<'db>>> {
        product_elems_by(ty, |ty| self.coverage_ty(ty))
    }

    fn coverage_product_pat(
        &mut self,
        body: FuncBody<'db>,
        elems: &[Id<Pat<'db>>],
        field_tys: &[InferTy<'db>],
    ) -> Option<CoveragePat<'db>> {
        match elems {
            [] => Some(CoveragePat::constant(CoverageHead::Ctor(
                CoverageCtor::Builtin(BuiltinCoverageCtor::Unit),
            ))),
            [elem] => self.coverage_pat(body, *elem, field_tys[0].clone()),
            [head, tail @ ..] => {
                let head = self.coverage_pat(body, *head, field_tys[0].clone())?;
                let tail = self.coverage_product_pat(body, tail, &field_tys[1..])?;
                Some(CoveragePat::constructor(
                    CoverageHead::Ctor(CoverageCtor::Builtin(BuiltinCoverageCtor::Pair)),
                    [head, tail],
                ))
            }
        }
    }

    fn coverage_lit_pat(&mut self, lit: &LitKind, expected: InferTy<'db>) -> CoveragePat<'db> {
        // A negative label (`-1`) is spelled with its sign before the digits.
        let signed = |value: &str| {
            value
                .strip_prefix('-')
                .map_or((false, value.to_owned()), |rest| (true, rest.to_owned()))
        };
        match lit {
            LitKind::Number(value) => {
                let (negative, digits) = signed(value);
                self.numeric_coverage_lit_pat(&digits, 10, negative, expected)
            }
            LitKind::Hex(value) => {
                let (negative, value) = signed(value);
                self.numeric_coverage_lit_pat(
                    value
                        .strip_prefix("0x")
                        .or_else(|| value.strip_prefix("0X"))
                        .unwrap_or(&value),
                    16,
                    negative,
                    expected,
                )
            }
            LitKind::String(value) => {
                CoveragePat::constant(CoverageHead::Literal(format!("string:{value}")))
            }
            LitKind::Error => unreachable!("error literals are filtered before coverage analysis"),
        }
    }

    fn numeric_coverage_lit_pat(
        &mut self,
        digits: &str,
        radix: u32,
        negative: bool,
        expected: InferTy<'db>,
    ) -> CoveragePat<'db> {
        let expected = self.coverage_ty(expected);
        if negative {
            let canonical = match &expected {
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Word),
                    args,
                } if args.is_empty() => canonical_word_negative_integer(digits, radix)
                    .map(|value| format!("word:{value}")),
                InferTy::Named {
                    ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Integer),
                    args,
                } if args.is_empty() => {
                    canonical_exact_unsigned_integer(digits, radix).map(|value| {
                        if value == "0" {
                            "integer:0".to_owned()
                        } else {
                            format!("integer:-{value}")
                        }
                    })
                }
                InferTy::Named {
                    ctor: TyCtor::User(user),
                    ..
                } if !crate::support::is_canonical_std_def_named(self.db, user.def, "uint256") => {
                    self.coverage_saw_label = true;
                    None
                }
                _ => None,
            };
            return CoveragePat::constant(CoverageHead::Literal(
                canonical.unwrap_or_else(|| format!("raw:{radix}:-{digits}")),
            ));
        }
        if let InferTy::Named {
            ctor: TyCtor::User(user),
            args,
        } = &expected
            && args.is_empty()
            && crate::support::is_canonical_std_def_named(self.db, user.def, "uint256")
        {
            // Numeric syntax and `uint256(word)` describe the same pattern.
            let key = canonical_exact_unsigned_integer(digits, radix)
                .map(|value| format!("word:{value}"))
                .unwrap_or_else(|| raw_numeric_literal_key(digits, radix));
            let inner = CoveragePat::constant(CoverageHead::Literal(key));
            return CoveragePat::constructor(
                CoverageHead::Ctor(CoverageCtor::User {
                    ty: user.def,
                    index: hir_nameres::CtorIndex::from_usize(0),
                }),
                vec![inner],
            );
        }
        let canonical = match expected {
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Word),
                args,
            } if args.is_empty() => {
                canonical_word_unsigned_integer(digits, radix).map(|value| format!("word:{value}"))
            }
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Integer),
                args,
            } if args.is_empty() => canonical_exact_unsigned_integer(digits, radix)
                .map(|value| format!("integer:{value}")),
            InferTy::Named {
                ctor: TyCtor::User(_),
                ..
            } => {
                self.coverage_saw_label = true;
                None
            }
            _ => None,
        };
        CoveragePat::constant(CoverageHead::Literal(
            canonical.unwrap_or_else(|| raw_numeric_literal_key(digits, radix)),
        ))
    }
}

/// Keeps duplicate detection for an identical source spelling when earlier
/// errors leave the expected type unavailable, or when programmatically
/// constructed malformed HIR cannot be normalized. The radix is part of the
/// key, so this fallback never guesses that distinct representations have the
/// same value.
fn raw_numeric_literal_key(digits: &str, radix: u32) -> String {
    format!("raw:{radix}:{digits}")
}

/// Converts an unsigned integer to its canonical 256-bit word value.
/// HIR literals originate in the lexer, but returning `None` keeps this helper
/// total for programmatically constructed HIR as well. Fixed limbs match
/// backend word wrapping and keep work linear in the source spelling length.
fn canonical_word_unsigned_integer(digits: &str, radix: u32) -> Option<String> {
    if digits.is_empty() || !(2..=16).contains(&radix) {
        return None;
    }

    let mut limbs = [0u32; 8];
    for ch in digits.chars() {
        let digit = ch.to_digit(radix)?;
        let mut carry = u64::from(digit);
        for limb in &mut limbs {
            let value = u64::from(*limb) * u64::from(radix) + carry;
            *limb = value as u32;
            carry = value >> 32;
        }
        let _ = carry;
    }

    let Some(high_index) = limbs.iter().rposition(|limb| *limb != 0) else {
        return Some("0".to_owned());
    };
    let mut canonical = format!("{:x}", limbs[high_index]);
    for limb in limbs[..high_index].iter().rev() {
        canonical.push_str(&format!("{limb:08x}"));
    }
    Some(canonical)
}

/// The 256-bit word of a negative literal `-digits`, as the expression `-1` at
/// `word` wraps: 2^256 minus the magnitude, modulo 2^256.
fn canonical_word_negative_integer(digits: &str, radix: u32) -> Option<String> {
    if digits.is_empty() || !(2..=16).contains(&radix) {
        return None;
    }
    let modulus = BigUint::from(1u8) << 256usize;
    let magnitude = BigUint::parse_bytes(digits.as_bytes(), radix)? % &modulus;
    Some(((&modulus - magnitude) % &modulus).to_str_radix(16))
}

fn canonical_exact_unsigned_integer(digits: &str, radix: u32) -> Option<String> {
    if digits.is_empty() || !(2..=16).contains(&radix) {
        return None;
    }
    BigUint::parse_bytes(digits.as_bytes(), radix).map(|value| value.to_str_radix(16))
}

impl<'db> ConstructorOracle<InferTy<'db>, CoverageHead<'db>> for InferCtx<'db> {
    type Error = ();

    fn constructor_space(
        &mut self,
        ty: &InferTy<'db>,
        seen: &[CoverageHead<'db>],
    ) -> Result<ConstructorSpace<CoverageHead<'db>>, Self::Error> {
        let ty = self.coverage_ty(ty.clone());
        if let Some(constructors) = self.finite_constructor_space(ty.clone()) {
            return Ok(ConstructorSpace::from_finite(
                seen,
                constructors.into_iter().map(CoverageHead::Ctor),
            ));
        }
        match ty {
            InferTy::Named {
                ctor:
                    TyCtor::Builtin(
                        crate::BuiltinTyCtor::Word
                        | crate::BuiltinTyCtor::String
                        | crate::BuiltinTyCtor::Integer,
                    ),
                args,
            } if args.is_empty() => Ok(ConstructorSpace::open()),
            InferTy::Named {
                ctor:
                    TyCtor::User(crate::UserTyCtor {
                        def,
                        kind: crate::UserTyCtorKind::Adt,
                    }),
                ..
            } if self.adt_lookup(def).is_some() => Ok(ConstructorSpace::open()),
            _ => Err(()),
        }
    }

    fn constructor_fields(
        &mut self,
        ty: &InferTy<'db>,
        head: &CoverageHead<'db>,
    ) -> Result<ConstructorFields<InferTy<'db>>, Self::Error> {
        match head {
            CoverageHead::Literal(_) => Ok(ConstructorFields::Fields(Vec::new())),
            CoverageHead::Ctor(ctor) => self
                .field_tys_for_ctor(ctor, ty.clone())
                .map(ConstructorFields::Fields)
                .ok_or(()),
        }
    }
}

#[cfg(test)]
mod literal_key_tests {
    use num_bigint::BigUint;

    use super::{
        canonical_exact_unsigned_integer, canonical_word_unsigned_integer, raw_numeric_literal_key,
    };

    #[test]
    fn numeric_literal_canonicalization_is_radix_and_width_independent() {
        const TWO_256: &str =
            "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        assert_eq!(
            canonical_word_unsigned_integer("00010", 10),
            canonical_word_unsigned_integer("000A", 16)
        );
        assert_eq!(
            canonical_word_unsigned_integer("340282366920938463463374607431768211455", 10),
            Some("ffffffffffffffffffffffffffffffff".to_owned())
        );
        assert_eq!(
            canonical_word_unsigned_integer(TWO_256, 10),
            canonical_word_unsigned_integer("0", 16)
        );
        assert_eq!(
            canonical_exact_unsigned_integer("00010", 10),
            canonical_exact_unsigned_integer("000A", 16)
        );
        assert_ne!(
            canonical_exact_unsigned_integer(TWO_256, 10),
            canonical_exact_unsigned_integer("0", 16)
        );
        let wide = BigUint::from(1u8) << 8_192usize;
        let wide_decimal = wide.to_str_radix(10);
        let wide_hex = wide.to_str_radix(16);
        assert_eq!(
            canonical_exact_unsigned_integer(&wide_decimal, 10),
            canonical_exact_unsigned_integer(&wide_hex, 16)
        );
        assert_eq!(raw_numeric_literal_key("0010", 10), "raw:10:0010");
        assert_ne!(
            raw_numeric_literal_key("0010", 10),
            raw_numeric_literal_key("10", 10)
        );
        assert_ne!(
            raw_numeric_literal_key("10", 10),
            raw_numeric_literal_key("a", 16)
        );
    }
}
