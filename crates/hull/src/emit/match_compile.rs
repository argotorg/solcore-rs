use super::*;

#[derive(Debug, Clone)]
pub(super) struct AdtLayout<'db> {
    pub(super) name: String,
    pub(super) target: Ty<'db>,
    pub(super) ctors: Vec<CtorLayout<'db>>,
}

#[derive(Debug, Clone)]
pub(super) struct CtorLayout<'db> {
    pub(super) name: String,
    pub(super) payload: Ty<'db>,
    pub(super) fields: Vec<SemTy<'db>>,
}

#[derive(Debug, Clone)]
struct Branch<'db> {
    binder: String,
    body: Vec<Stmt<'db>>,
    /// The pattern of the source arm that the test of this constructor is
    /// located at (see [`constructor_spans`]).
    span: Span<'db>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Occurrence(Vec<usize>);

#[derive(Debug, Clone)]
struct MatchColumn<'db> {
    occurrence: Occurrence,
    ty: SemTy<'db>,
    span: Span<'db>,
}

/// The row of one source arm. `span` is the arm, and `pats` are the patterns of
/// the columns that remain to be tested.
#[derive(Debug, Clone)]
struct MatchRow<'db> {
    span: Span<'db>,
    /// The patterns of the arm, from the first to the last.
    patterns: Span<'db>,
    /// The text of each variable that the patterns of the arm bind, in the
    /// order of the text.
    variables: Vec<Span<'db>>,
    pats: Vec<SpannedPat<'db>>,
    bindings: Vec<(PatVar<'db>, Occurrence)>,
    body: Vec<MonoStmt<'db>>,
}

/// A pattern variable: its name, the span of its pattern and, when it may be
/// listed, the debug binder.
#[derive(Debug, Clone)]
struct PatVar<'db> {
    name: String,
    span: Span<'db>,
    binder: DebugBinder,
}

/// A pattern and the source text it was written as. A pattern that stands in for
/// a wildcard that was expanded into the fields of a constructor has the span of
/// the pattern it was expanded from.
#[derive(Debug, Clone)]
struct SpannedPat<'db> {
    span: Span<'db>,
    pat: MatrixPat<'db>,
}

#[derive(Debug, Clone)]
enum MatrixPat<'db> {
    Wildcard,
    Var {
        var: PatVar<'db>,
    },
    Lit {
        lit: LitKind,
    },
    Con {
        ctor: String,
        args: Vec<SpannedPat<'db>>,
    },
    Tuple {
        elems: Vec<SpannedPat<'db>>,
    },
    ComptimeLabel,
    Error,
}

#[derive(Debug, Clone)]
enum DecisionTree<'db> {
    Leaf {
        /// The source arm.
        span: Span<'db>,
        /// The patterns of the arm.
        patterns: Span<'db>,
        bindings: Vec<(PatVar<'db>, Occurrence)>,
        body: Vec<MonoStmt<'db>>,
    },
    Fail {
        span: Span<'db>,
    },
    Product {
        occurrence: Occurrence,
        fields: Vec<Ty<'db>>,
        subtree: Box<DecisionTree<'db>>,
    },
    Switch(CtorSwitch<'db>),
    AtomicSwitch(LitSwitch<'db>),
}

/// A test of the constructor of a value, with a decision for each constructor
/// that a pattern names and a default for the others.
#[derive(Debug, Clone)]
struct CtorSwitch<'db> {
    occurrence: Occurrence,
    layout: AdtLayout<'db>,
    /// For each constructor of `layout`, the pattern that its test is
    /// located at.
    spans: Vec<Span<'db>>,
    branches: Vec<CtorDecision<'db>>,
    default: Option<Box<DecisionTree<'db>>>,
}

/// A test of a value against literals, with a default for the others.
#[derive(Debug, Clone)]
struct LitSwitch<'db> {
    occurrence: Occurrence,
    target: Ty<'db>,
    branches: Vec<AtomicDecision<'db>>,
    /// The pattern that the test of the default alternative is located at.
    default_span: Span<'db>,
    default: Option<Box<DecisionTree<'db>>>,
}

#[derive(Debug, Clone)]
struct CtorDecision<'db> {
    index: usize,
    tree: DecisionTree<'db>,
}

#[derive(Debug, Clone)]
struct AtomicDecision<'db> {
    lit: LitKind,
    /// The pattern that the test of this literal is located at.
    span: Span<'db>,
    tree: DecisionTree<'db>,
}

struct MatchMatrix<'db> {
    columns: Vec<MatchColumn<'db>>,
    rows: Vec<MatchRow<'db>>,
}

struct MatrixState<'db> {
    test: MatchColumn<'db>,
    rest: Vec<MatchColumn<'db>>,
    rows: Vec<MatchRow<'db>>,
}

impl<'db> MatchMatrix<'db> {
    fn new(columns: Vec<MatchColumn<'db>>, rows: Vec<MatchRow<'db>>) -> Self {
        Self { columns, rows }
    }

    fn rows_is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn fail_span(&self, fallback: Span<'db>) -> Span<'db> {
        self.columns
            .first()
            .map(|column| column.span)
            .unwrap_or(fallback)
    }

    fn columns_is_empty(&self) -> bool {
        self.columns.is_empty()
    }

    fn first_row_is_var_like(&self) -> bool {
        self.rows
            .first()
            .is_some_and(|row| row.pats.iter().all(SpannedPat::is_var_like))
    }

    fn into_first_leaf(self) -> DecisionTree<'db> {
        let row = self.rows.into_iter().next().expect("row exists");
        DecisionTree::Leaf {
            span: row.span,
            patterns: row.patterns,
            bindings: row.bindings,
            body: row.body,
        }
    }

    fn into_var_like_leaf(self) -> DecisionTree<'db> {
        let row = self.rows.into_iter().next().expect("row exists");
        let MatchRow {
            span,
            patterns,
            variables: _,
            pats,
            mut bindings,
            body,
        } = row;
        for (pat, column) in pats.into_iter().zip(self.columns) {
            if let MatrixPat::Var { var } = pat.pat {
                bindings.push((var, column.occurrence));
            }
        }
        DecisionTree::Leaf {
            span,
            patterns,
            bindings,
            body,
        }
    }

    fn into_selected_state(mut self) -> MatrixState<'db> {
        debug_assert!(!self.columns.is_empty());
        let selected = select_match_column(&self.columns, &self.rows);
        move_selected_column_to_front(&mut self.columns, selected);
        move_selected_pat_to_front(&mut self.rows, selected);
        let test = self.columns.remove(0);
        MatrixState {
            test,
            rest: self.columns,
            rows: self.rows,
        }
    }
}

impl<'db> MatrixState<'db> {
    fn first_col(&self) -> Vec<&MatrixPat<'db>> {
        self.rows
            .iter()
            .filter_map(|row| row.pats.first().map(|pat| &pat.pat))
            .collect()
    }

    fn into_default(self) -> (Vec<MatchRow<'db>>, Vec<MatchColumn<'db>>) {
        default_rows(self.test.occurrence, self.rows, self.rest)
    }
}

impl<'db> Emitter<'db> {
    pub(super) fn emit_match(
        &mut self,
        span: Span<'db>,
        scrutinees: &[MonoExpr<'db>],
        arms: &[MonoArm<'db>],
    ) -> Vec<Stmt<'db>> {
        if scrutinees.is_empty() {
            self.push(span, EmitDiagnosticKind::EmptyMatch);
            return vec![Stmt {
                span,
                kind: StmtKind::Revert("empty match".to_owned()),
            }];
        }
        if arms.is_empty() {
            self.push(span, EmitDiagnosticKind::EmptyMatch);
            return vec![Stmt {
                span,
                kind: StmtKind::Revert("empty match".to_owned()),
            }];
        }

        let mut materialized_scrutinees = Vec::new();
        let mut scrutinee_exprs = Vec::with_capacity(scrutinees.len());
        for scrutinee in scrutinees {
            let mut expr = self.emit_expr(scrutinee);
            if matches!(
                &expr.kind,
                ExprKind::Word(_) | ExprKind::Bool(_) | ExprKind::Unit | ExprKind::Var(_)
            ) {
                // The expression of a variable has the span of its declaration,
                // and a folded literal that of the request that produced it. The
                // code that reads the scrutinee is located at the scrutinee.
                expr.span = scrutinee.span;
                scrutinee_exprs.push(expr);
                continue;
            }
            let temp = self.fresh_temp("match_scrutinee");
            let ty = expr.ty.clone();
            materialized_scrutinees.push(Stmt {
                span: scrutinee.span,
                kind: StmtKind::Let {
                    binds: DebugBinder::default(),
                    name: temp.clone().into(),
                    ty: ty.clone(),
                },
            });
            materialized_scrutinees.push(Stmt {
                span: scrutinee.span,
                kind: StmtKind::Assign {
                    binds: DebugBinder::default(),
                    lhs: Expr::var(scrutinee.span, temp.clone(), ty.clone()),
                    rhs: expr,
                },
            });
            scrutinee_exprs.push(Expr::var(scrutinee.span, temp, ty));
        }
        let columns = scrutinees
            .iter()
            .enumerate()
            .map(|(index, scrutinee)| MatchColumn {
                occurrence: Occurrence(vec![index]),
                ty: scrutinee.ty.ty(),
                span: scrutinee.span,
            })
            .collect::<Vec<_>>();
        let rows = arms
            .iter()
            .filter_map(|arm| {
                if arm.pats.len() != scrutinees.len() {
                    self.push(
                        arm.span,
                        EmitDiagnosticKind::UnsupportedMonoConstruct {
                            construct: "match arm arity mismatch".to_owned(),
                        },
                    );
                    return None;
                }
                let pats: Vec<SpannedPat<'db>> =
                    arm.pats.iter().map(|pat| matrix_pat(self, pat)).collect();
                let mut variables = Vec::new();
                for pat in &pats {
                    pat.collect_variables(&mut variables);
                }
                // Patterns of one arm are in one body, so they share an anchor.
                let patterns = arm
                    .pats
                    .iter()
                    .map(|pat| pat.span)
                    .reduce(|first, last| {
                        if first.anchor() == last.anchor() {
                            first + last
                        } else {
                            first
                        }
                    })
                    .unwrap_or(arm.span);
                Some(MatchRow {
                    span: arm.span,
                    patterns,
                    variables,
                    pats,
                    bindings: Vec::new(),
                    body: arm.body.clone(),
                })
            })
            .collect::<Vec<_>>();
        if rows.is_empty() {
            self.push(span, EmitDiagnosticKind::EmptyMatch);
            return vec![Stmt {
                span,
                kind: StmtKind::Revert("empty match".to_owned()),
            }];
        }

        let mut occurrences = columns
            .iter()
            .zip(scrutinee_exprs)
            .map(|(column, expr)| (column.occurrence.clone(), expr))
            .collect::<BTreeMap<_, _>>();
        let tree = self.compile_match_matrix(span, MatchMatrix::new(columns, rows));
        materialized_scrutinees.extend(self.tree_to_body(span, &mut occurrences, &tree));
        materialized_scrutinees
    }

    fn compile_match_matrix(
        &mut self,
        span: Span<'db>,
        matrix: MatchMatrix<'db>,
    ) -> DecisionTree<'db> {
        if matrix.rows_is_empty() {
            let span = matrix.fail_span(span);
            self.push(span, EmitDiagnosticKind::NonExhaustiveMatch);
            return DecisionTree::Fail { span };
        }
        if matrix.columns_is_empty() {
            return matrix.into_first_leaf();
        }
        if matrix.first_row_is_var_like() {
            return matrix.into_var_like_leaf();
        }

        let state = matrix.into_selected_state();
        let first_col = state.first_col();

        if let Some(fields) = self.product_column_fields(&state.test, &first_col) {
            drop(first_col);
            return self.compile_product_column(span, state, fields);
        }

        let head_ctors = head_constructor_indices(
            self.adt_layout_for_sem_ty(state.test.ty, state.test.span)
                .as_ref(),
            &first_col,
        );
        if !head_ctors.is_empty() {
            drop(first_col);
            return self.compile_constructor_switch(span, state, head_ctors);
        }

        let head_lits = head_literals(&first_col);
        if !head_lits.is_empty() {
            drop(first_col);
            return self.compile_atomic_switch(span, state, head_lits);
        }

        if first_col
            .iter()
            .any(|pat| matches!(pat, MatrixPat::ComptimeLabel))
        {
            self.push(
                span,
                EmitDiagnosticKind::UnsupportedMonoConstruct {
                    construct: "unevaluated comptime match label".to_owned(),
                },
            );
            return DecisionTree::Fail { span };
        }

        drop(first_col);
        for row in &state.rows {
            if let Some(pat) = row.pats.first()
                && !pat.pat.is_var_like()
            {
                self.push_discarded_match_pattern(row.span, &pat.pat, state.test.ty);
            }
        }
        let (rows, columns) = state.into_default();
        self.compile_match_matrix(span, MatchMatrix::new(columns, rows))
    }

    fn product_column_fields(
        &mut self,
        test: &MatchColumn<'db>,
        first_col: &[&MatrixPat<'db>],
    ) -> Option<Vec<SemTy<'db>>> {
        let tuple_fields = first_col
            .iter()
            .any(|pat| matches!(pat, MatrixPat::Tuple { .. }))
            .then(|| sem_product_fields_shallow(self.db, test.ty));
        let single_ctor_layout = self
            .adt_layout_for_sem_ty(test.ty, test.span)
            .filter(|layout| layout.ctors.len() == 1);
        let fields = match (tuple_fields, single_ctor_layout) {
            (Some(fields), _) => fields,
            (None, Some(layout))
                if first_col
                    .iter()
                    .any(|pat| matches!(pat, MatrixPat::Con { .. })) =>
            {
                let ctor = layout.ctors.into_iter().next()?;
                ctor.fields
            }
            _ => return None,
        };
        Some(fields)
    }

    fn compile_product_column(
        &mut self,
        span: Span<'db>,
        state: MatrixState<'db>,
        fields: Vec<SemTy<'db>>,
    ) -> DecisionTree<'db> {
        let MatrixState { test, rest, rows } = state;

        let child_columns = child_columns(&test.occurrence, &fields, test.span);
        let mut next_columns = child_columns;
        next_columns.extend(rest);
        let mut next_rows = Vec::new();
        for row in rows {
            let row_span = row.span;
            let (first, row_rest) = split_row(row);
            let SpannedPat {
                span: pat_span,
                pat,
            } = first;
            match pat {
                MatrixPat::Tuple { elems, .. } => {
                    next_rows.push(row_with_pats(row_rest, elems));
                }
                MatrixPat::Con { ctor, args, .. } if self.single_ctor_matches(test.ty, &ctor) => {
                    next_rows.push(row_with_pats(row_rest, args));
                }
                MatrixPat::Var { var, .. } => {
                    next_rows.push(row_with_binding_and_wildcards(
                        row_rest,
                        var,
                        test.occurrence.clone(),
                        fields.len(),
                        pat_span,
                    ));
                }
                MatrixPat::Wildcard => {
                    next_rows.push(row_with_wildcards(row_rest, fields.len(), pat_span));
                }
                MatrixPat::Error => {
                    next_rows.push(row_with_wildcards(row_rest, fields.len(), pat_span));
                }
                unsupported @ (MatrixPat::Con { .. }
                | MatrixPat::Lit { .. }
                | MatrixPat::ComptimeLabel) => {
                    self.push_discarded_match_pattern(row_span, &unsupported, test.ty);
                }
            }
        }

        let field_tys = fields
            .iter()
            .map(|field| self.hull_ty(*field, test.span))
            .collect();
        DecisionTree::Product {
            occurrence: test.occurrence,
            fields: field_tys,
            subtree: Box::new(
                self.compile_match_matrix(span, MatchMatrix::new(next_columns, next_rows)),
            ),
        }
    }

    fn compile_constructor_switch(
        &mut self,
        span: Span<'db>,
        state: MatrixState<'db>,
        head_ctors: Vec<usize>,
    ) -> DecisionTree<'db> {
        let MatrixState { test, rest, rows } = state;
        let Some(layout) = self.adt_layout_for_sem_ty(test.ty, test.span) else {
            self.push(
                test.span,
                EmitDiagnosticKind::MissingAdtLayout {
                    adt: test.ty.display(self.db),
                },
            );
            return DecisionTree::Fail { span };
        };
        for row in &rows {
            let Some(pat) = row.pats.first() else {
                continue;
            };
            let supported = match &pat.pat {
                MatrixPat::Con { ctor, .. } => constructor_index(&layout, ctor).is_some(),
                MatrixPat::Var { .. } | MatrixPat::Wildcard | MatrixPat::Error => true,
                MatrixPat::Tuple { .. } | MatrixPat::Lit { .. } | MatrixPat::ComptimeLabel => false,
            };
            if !supported {
                self.push_discarded_match_pattern(row.span, &pat.pat, test.ty);
            }
        }
        let spans = constructor_spans(&layout, &rows, test.span);
        let include_default = head_ctors.len() != layout.ctors.len();
        let (projected_branches, default_rows) =
            project_constructor_rows(&test, &layout, &head_ctors, rows, include_default);

        let mut branches = Vec::new();
        for (index, next_rows) in head_ctors.iter().copied().zip(projected_branches) {
            let ctor = &layout.ctors[index];
            let child_cols = child_columns(&test.occurrence, &ctor.fields, test.span);
            let mut next_columns = child_cols;
            next_columns.extend_from_slice(&rest);
            branches.push(CtorDecision {
                index,
                tree: self.compile_match_matrix(span, MatchMatrix::new(next_columns, next_rows)),
            });
        }

        let default = if !include_default {
            None
        } else if default_rows.is_empty() {
            self.push(test.span, EmitDiagnosticKind::NonExhaustiveMatch);
            Some(Box::new(DecisionTree::Fail { span: test.span }))
        } else {
            Some(Box::new(self.compile_match_matrix(
                span,
                MatchMatrix::new(rest, default_rows),
            )))
        };

        DecisionTree::Switch(CtorSwitch {
            occurrence: test.occurrence,
            layout,
            spans,
            branches,
            default,
        })
    }

    fn compile_atomic_switch(
        &mut self,
        span: Span<'db>,
        state: MatrixState<'db>,
        head_lits: Vec<LitKind>,
    ) -> DecisionTree<'db> {
        let MatrixState { test, rest, rows } = state;
        for row in &rows {
            let Some(pat) = row.pats.first() else {
                continue;
            };
            let supported = match &pat.pat {
                MatrixPat::Lit { lit } => {
                    matches!(lit, LitKind::Number(_) | LitKind::Hex(_)) && head_lits.contains(lit)
                }
                MatrixPat::Var { .. } | MatrixPat::Wildcard | MatrixPat::Error => true,
                MatrixPat::Con { .. } | MatrixPat::Tuple { .. } | MatrixPat::ComptimeLabel => false,
            };
            if !supported {
                self.push_discarded_match_pattern(row.span, &pat.pat, test.ty);
            }
        }
        let lit_spans = head_lits
            .iter()
            .map(|lit| {
                first_serving_span(
                    &rows,
                    test.span,
                    |pat| matches!(pat, MatrixPat::Lit { lit: candidate } if candidate == lit),
                )
            })
            .collect::<Vec<_>>();
        let default_span = first_serving_span(&rows, test.span, |_| false);
        let (projected_branches, default_rows) = project_atomic_rows(&test, &head_lits, rows);

        let mut branches = Vec::new();
        for ((lit, lit_span), next_rows) in
            head_lits.into_iter().zip(lit_spans).zip(projected_branches)
        {
            branches.push(AtomicDecision {
                lit,
                span: lit_span,
                tree: self.compile_match_matrix(span, MatchMatrix::new(rest.clone(), next_rows)),
            });
        }

        let default = if default_rows.is_empty() {
            self.push(test.span, EmitDiagnosticKind::NonExhaustiveMatch);
            Some(Box::new(DecisionTree::Fail { span: test.span }))
        } else {
            Some(Box::new(self.compile_match_matrix(
                span,
                MatchMatrix::new(rest, default_rows),
            )))
        };

        DecisionTree::AtomicSwitch(LitSwitch {
            occurrence: test.occurrence,
            target: self.hull_ty(test.ty, test.span),
            branches,
            default_span,
            default,
        })
    }

    fn single_ctor_matches(&mut self, ty: SemTy<'db>, ctor: &str) -> bool {
        self.adt_layout_for_sem_ty(ty, self.module.span(self.db))
            .filter(|layout| layout.ctors.len() == 1)
            .is_some_and(|layout| {
                constructor_name_matches(ctor, &layout.name, &layout.ctors[0].name)
            })
    }

    fn push_discarded_match_pattern(
        &mut self,
        span: Span<'db>,
        pat: &MatrixPat<'db>,
        scrutinee_ty: SemTy<'db>,
    ) {
        let construct = match pat {
            MatrixPat::Lit {
                lit: LitKind::String(literal),
            } => format!("string literal match pattern `{literal}`"),
            MatrixPat::Lit { .. } => format!(
                "literal match pattern incompatible with `{}`",
                scrutinee_ty.display(self.db)
            ),
            MatrixPat::Con { ctor, .. } => format!(
                "constructor match pattern `{ctor}` incompatible with `{}`",
                scrutinee_ty.display(self.db)
            ),
            MatrixPat::Tuple { .. } => format!(
                "tuple match pattern incompatible with `{}`",
                scrutinee_ty.display(self.db)
            ),
            MatrixPat::ComptimeLabel => "unevaluated comptime match label".to_owned(),
            MatrixPat::Wildcard | MatrixPat::Var { .. } | MatrixPat::Error => {
                "invalid match pattern".to_owned()
            }
        };
        self.push(
            span,
            EmitDiagnosticKind::UnsupportedMonoConstruct { construct },
        );
    }

    /// Turns a decision tree into statements. `span` is the text of the statements
    /// that join the parts of the tree (a switch, and the revert of a product
    /// whose value is missing): the whole `match` at the root, and in the body of
    /// an alternative the pattern that its test is located at. A leaf, whose
    /// bindings and block have texts of their own, and a failure, which has the
    /// span of its own, do not use it.
    fn tree_to_body(
        &mut self,
        span: Span<'db>,
        occurrences: &mut BTreeMap<Occurrence, Expr<'db>>,
        tree: &DecisionTree<'db>,
    ) -> Vec<Stmt<'db>> {
        match tree {
            DecisionTree::Leaf {
                span: arm,
                patterns,
                bindings,
                body,
            } => self.with_scope(|this| {
                let mut materialized = Vec::new();
                let mut captured = Vec::new();
                // Pattern bindings are simultaneous: every initializer must
                // read the scrutinees before any source name is shadowed. The
                // reads happen before any variable of the arm is bound, so they
                // are located at the patterns of the arm, which start before
                // every variable.
                //
                // A variable is bound in its turn. Where the bindings are made in
                // the order of the text, each is located at its variable: the
                // variables before it are bound, and are the ones that the text
                // before it makes visible. Otherwise no order of the text matches
                // the bindings, and they have no location. Variables that have
                // no text of their own, as in the patterns that the compiler
                // builds, are located at the patterns.
                let own_text = bindings.iter().any(|(var, _)| var.span != *patterns);
                let in_text_order = bindings.windows(2).all(|pair| {
                    let (before, after) = (pair[0].0.span, pair[1].0.span);
                    before.anchor() == after.anchor() && before.end() <= after.begin()
                });
                for (var, occurrence) in bindings {
                    let span = *patterns;
                    if let Some(expr) = occurrences.get(occurrence).cloned() {
                        let temp = this.fresh_temp("match_bind");
                        materialized.push(Stmt {
                            span,
                            kind: StmtKind::Let {
                                name: temp.clone().into(),
                                ty: expr.ty.clone(),
                                binds: DebugBinder::default(),
                            },
                        });
                        materialized.push(Stmt {
                            span,
                            kind: StmtKind::Assign {
                                lhs: Expr::var(span, temp.clone(), expr.ty.clone()),
                                rhs: expr.clone(),
                                binds: DebugBinder::default(),
                            },
                        });
                        captured.push((var, Expr::var(span, temp, expr.ty)));
                    }
                }
                for (var, rhs) in captured {
                    let span = if !own_text {
                        *patterns
                    } else if in_text_order {
                        var.span
                    } else {
                        no_text(*patterns)
                    };
                    let name = var.name.clone();
                    materialized.push(Stmt {
                        span,
                        kind: StmtKind::Let {
                            name: name.clone().into(),
                            ty: rhs.ty.clone(),
                            binds: DebugBinder::default(),
                        },
                    });
                    let lhs = Expr::var(span, name.clone(), rhs.ty.clone());
                    // The reads of the variable in the arm are at the text of the
                    // variable, whether or not its binding has a location.
                    let read = Expr::var(var.span, name.clone(), rhs.ty.clone());
                    materialized.push(Stmt {
                        span,
                        kind: StmtKind::Assign {
                            lhs,
                            rhs,
                            binds: var.binder,
                        },
                    });
                    this.bind_expr(name, read);
                }
                materialized.extend(this.emit_stmts(body));
                // The arm's binders and locals belong to this lexical scope,
                // including when a product match needs no runtime switch.
                vec![Stmt {
                    span: *arm,
                    kind: StmtKind::Block(materialized),
                }]
            }),
            DecisionTree::Fail { span } => vec![Stmt {
                span: *span,
                kind: StmtKind::Revert("non-exhaustive match".to_owned()),
            }],
            DecisionTree::Product {
                occurrence,
                fields,
                subtree,
            } => {
                let Some(base) = occurrences.get(occurrence).cloned() else {
                    return vec![Stmt {
                        span,
                        kind: StmtKind::Revert("missing product occurrence".to_owned()),
                    }];
                };
                let mut next = occurrences.clone();
                for (index, expr) in product_field_exprs(base, fields).into_iter().enumerate() {
                    let mut child = occurrence.0.clone();
                    child.push(index);
                    next.insert(Occurrence(child), expr);
                }
                self.tree_to_body(span, &mut next, subtree)
            }
            DecisionTree::Switch(switch) => {
                vec![self.switch_tree_to_stmt(span, occurrences, switch)]
            }
            DecisionTree::AtomicSwitch(switch) => {
                vec![self.atomic_tree_to_stmt(span, occurrences, switch)]
            }
        }
    }

    /// The expression a switch tests. The scrutinee of the `match` is located at
    /// its source text (see `emit_match`). The value of a field of a pattern is
    /// read for the test of that pattern, so it is located at the pattern that
    /// the first test is located at. When no arm names the first constructor,
    /// that is the wildcard or variable that serves it, as in `inside` of the
    /// fixture `match_positions`.
    fn tested_occurrence(
        occurrences: &BTreeMap<Occurrence, Expr<'db>>,
        occurrence: &Occurrence,
        first_test: Option<Span<'db>>,
    ) -> Option<Expr<'db>> {
        let mut scrutinee = occurrences.get(occurrence).cloned()?;
        if occurrence.0.len() > 1
            && let Some(first_test) = first_test
        {
            scrutinee.span = first_test;
        }
        Some(scrutinee)
    }

    fn switch_tree_to_stmt(
        &mut self,
        span: Span<'db>,
        occurrences: &BTreeMap<Occurrence, Expr<'db>>,
        switch: &CtorSwitch<'db>,
    ) -> Stmt<'db> {
        let CtorSwitch {
            occurrence,
            layout,
            spans,
            branches: decisions,
            default,
        } = switch;
        let default = default.as_deref();
        let Some(scrutinee) =
            Self::tested_occurrence(occurrences, occurrence, spans.first().copied())
        else {
            return Stmt {
                span,
                kind: StmtKind::Revert("missing switch occurrence".to_owned()),
            };
        };
        let mut branches = Vec::new();
        for (index, ctor) in layout.ctors.iter().enumerate() {
            // The pattern that the test of this constructor is located at, and
            // that the payload read and the bindings of the alternative belong to.
            let ctor_span = spans[index];
            let binder = self.fresh_alt();
            let payload = Expr::var(ctor_span, binder.clone(), ctor.payload.clone());
            let body_tree = decisions
                .iter()
                .find(|decision| decision.index == index)
                .map(|decision| &decision.tree)
                .or(default);
            let body = if let Some(tree) = body_tree {
                let mut next = occurrences.clone();
                for (field_index, expr) in product_field_exprs(
                    payload.clone(),
                    &ctor
                        .fields
                        .iter()
                        .map(|field| self.hull_ty(*field, span))
                        .collect::<Vec<_>>(),
                )
                .into_iter()
                .enumerate()
                {
                    let mut child = occurrence.0.clone();
                    child.push(field_index);
                    next.insert(Occurrence(child), expr);
                }
                let mut body = self.tree_to_body(ctor_span, &mut next, tree);
                if decisions.iter().any(|decision| decision.index == index) {
                    body.insert(
                        0,
                        Stmt {
                            span: ctor_span,
                            kind: StmtKind::Comment(source_constructor_comment(&ctor.name)),
                        },
                    );
                }
                body
            } else {
                vec![Stmt {
                    span: ctor_span,
                    kind: StmtKind::Revert(format!("unreachable constructor: {}", ctor.name)),
                }]
            };
            branches.push(Branch {
                binder,
                body,
                span: ctor_span,
            });
        }
        build_nested_sum_match(span, scrutinee, layout.target.clone(), branches)
    }

    fn atomic_tree_to_stmt(
        &mut self,
        span: Span<'db>,
        occurrences: &mut BTreeMap<Occurrence, Expr<'db>>,
        switch: &LitSwitch<'db>,
    ) -> Stmt<'db> {
        let LitSwitch {
            occurrence,
            target,
            branches,
            default_span,
            default,
        } = switch;
        let default_span = *default_span;
        let default = default.as_deref();
        let first_test = branches.first().map_or(default_span, |branch| branch.span);
        let Some(scrutinee) = Self::tested_occurrence(occurrences, occurrence, Some(first_test))
        else {
            return Stmt {
                span,
                kind: StmtKind::Revert("missing atomic occurrence".to_owned()),
            };
        };
        let mut alts = branches
            .iter()
            .map(|branch| Alt {
                span: branch.span,
                pat: Pat {
                    span: branch.span,
                    kind: hull_lit_pat(&branch.lit),
                },
                binder: self.fresh_alt().into(),
                body: self.tree_to_body(branch.span, occurrences, &branch.tree),
            })
            .collect::<Vec<_>>();
        if let Some(default) = default {
            alts.push(Alt {
                span: default_span,
                pat: Pat {
                    span: default_span,
                    kind: PatKind::Wildcard,
                },
                binder: self.fresh_alt().into(),
                body: self.tree_to_body(default_span, occurrences, default),
            });
        }
        Stmt {
            span,
            kind: StmtKind::Match {
                target: target.clone(),
                scrutinee,
                alts,
                condition: Default::default(),
            },
        }
    }
}

impl MatrixPat<'_> {
    fn is_var_like(&self) -> bool {
        matches!(
            self,
            MatrixPat::Wildcard | MatrixPat::Var { .. } | MatrixPat::Error
        )
    }
}

impl<'db> SpannedPat<'db> {
    fn is_var_like(&self) -> bool {
        self.pat.is_var_like()
    }

    /// Adds the text of each variable of the pattern to `found`.
    fn collect_variables(&self, found: &mut Vec<Span<'db>>) {
        match &self.pat {
            MatrixPat::Var { var } => found.push(var.span),
            MatrixPat::Con { args, .. } => {
                args.iter().for_each(|arg| arg.collect_variables(found));
            }
            MatrixPat::Tuple { elems } => {
                elems.iter().for_each(|elem| elem.collect_variables(found));
            }
            MatrixPat::Wildcard
            | MatrixPat::Lit { .. }
            | MatrixPat::ComptimeLabel
            | MatrixPat::Error => {}
        }
    }
}

/// A span of no text at the start of `span`: the code that it locates has no
/// location.
fn no_text<'db>(span: Span<'db>) -> Span<'db> {
    Span::new(span.anchor(), span.begin(), span.begin())
}

fn matrix_pat<'db>(emitter: &mut Emitter<'db>, pat: &MonoPat<'db>) -> SpannedPat<'db> {
    let db = emitter.db;
    let matrix = match &pat.kind {
        MonoPatKind::Wildcard => MatrixPat::Wildcard,
        MonoPatKind::Var(id) => MatrixPat::Var {
            var: PatVar {
                name: id.name.clone(),
                span: pat.span,
                binder: emitter.source_binder(&id.name, id.span, id.ty.ty()),
            },
        },
        MonoPatKind::Lit(lit) => MatrixPat::Lit {
            lit: wrap_word_lit_kind(lit),
        },
        MonoPatKind::Con { ctor, args }
            if ctor.is_builtin_ctor(db, MonoBuiltinCtor::Unit) && args.is_empty() =>
        {
            MatrixPat::Tuple { elems: Vec::new() }
        }
        MonoPatKind::Con { ctor, args }
            if ctor.is_builtin_ctor(db, MonoBuiltinCtor::Pair) && args.len() == 2 =>
        {
            MatrixPat::Tuple {
                elems: args.iter().map(|pat| matrix_pat(emitter, pat)).collect(),
            }
        }
        MonoPatKind::Con { ctor, args } => MatrixPat::Con {
            ctor: ctor.name.clone(),
            args: args.iter().map(|pat| matrix_pat(emitter, pat)).collect(),
        },
        MonoPatKind::Tuple(elems) => MatrixPat::Tuple {
            elems: elems.iter().map(|pat| matrix_pat(emitter, pat)).collect(),
        },
        MonoPatKind::ComptimeLabel(_) => MatrixPat::ComptimeLabel,
        MonoPatKind::Error => MatrixPat::Error,
    };
    SpannedPat {
        span: pat.span,
        pat: matrix,
    }
}

fn sem_product_fields_shallow<'db>(db: &'db dyn hir_ty::Db, ty: SemTy<'db>) -> Vec<SemTy<'db>> {
    match ty.kind(db) {
        SemTyKind::Tuple(elems) => elems.to_vec(),
        SemTyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
            args,
        } if args.is_empty() => Vec::new(),
        SemTyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => args.to_vec(),
        _ => vec![ty],
    }
}

fn select_match_column<'db>(columns: &[MatchColumn<'db>], rows: &[MatchRow<'db>]) -> usize {
    let mut best_index = 0;
    let mut best_score = 0;
    let mut best_depth = usize::MAX;
    for (index, column) in columns.iter().enumerate() {
        let score = rows
            .iter()
            .filter(|row| row.pats.get(index).is_some_and(|pat| !pat.is_var_like()))
            .count();
        let depth = column.occurrence.0.len();
        if score > best_score || (score == best_score && depth < best_depth) {
            best_index = index;
            best_score = score;
            best_depth = depth;
        }
    }
    best_index
}

fn move_selected_column_to_front<'db>(columns: &mut Vec<MatchColumn<'db>>, selected: usize) {
    if selected < columns.len() {
        let column = columns.remove(selected);
        columns.insert(0, column);
    }
}

fn move_selected_pat_to_front<'db>(rows: &mut [MatchRow<'db>], selected: usize) {
    for row in rows {
        if selected < row.pats.len() {
            let pat = row.pats.remove(selected);
            row.pats.insert(0, pat);
        }
    }
}

fn split_row<'db>(mut row: MatchRow<'db>) -> (SpannedPat<'db>, MatchRow<'db>) {
    let first = if row.pats.is_empty() {
        SpannedPat {
            span: row.span,
            pat: MatrixPat::Wildcard,
        }
    } else {
        row.pats.remove(0)
    };
    (first, row)
}

fn row_with_pats<'db>(mut row: MatchRow<'db>, mut prefix: Vec<SpannedPat<'db>>) -> MatchRow<'db> {
    prefix.extend(row.pats);
    row.pats = prefix;
    row
}

/// Replaces the first column by `count` wildcards. They stand in for the
/// pattern at `span`, which they keep as their text.
fn row_with_wildcards<'db>(row: MatchRow<'db>, count: usize, span: Span<'db>) -> MatchRow<'db> {
    let wildcards = (0..count)
        .map(|_| SpannedPat {
            span,
            pat: MatrixPat::Wildcard,
        })
        .collect::<Vec<_>>();
    row_with_pats(row, wildcards)
}

fn row_with_binding_and_wildcards<'db>(
    mut row: MatchRow<'db>,
    var: PatVar<'db>,
    occurrence: Occurrence,
    count: usize,
    span: Span<'db>,
) -> MatchRow<'db> {
    row.bindings.push((var, occurrence));
    row_with_wildcards(row, count, span)
}

/// The text that a test is located at. A test serves the arms whose pattern in
/// its column is the constructor or literal that it tests, and, when no arm
/// names it, the arms whose pattern is a wildcard or a variable: the test sends
/// execution to the first of the arms that name it. It is located at the pattern
/// of that arm, as [`located`] says. An arm that follows an arm that matches
/// everything that is left is never reached, so it names nothing. `fallback` is
/// used when no arm is served, as in a `match` that is not exhaustive.
fn first_serving_span<'db>(
    rows: &[MatchRow<'db>],
    fallback: Span<'db>,
    names: impl Fn(&MatrixPat<'db>) -> bool,
) -> Span<'db> {
    // The arms before the first that matches everything that is left.
    let reached = rows
        .iter()
        .take_while(|row| !row.pats.iter().all(SpannedPat::is_var_like))
        .count();
    let serving = |rows: &[MatchRow<'db>], wanted: &dyn Fn(&SpannedPat<'db>) -> bool| {
        rows.iter().find_map(|row| {
            row.pats
                .first()
                .filter(|pat| wanted(pat))
                .map(|pat| located(row, pat))
        })
    };
    serving(&rows[..reached], &|pat| names(&pat.pat))
        .or_else(|| serving(rows, &|pat| pat.is_var_like()))
        .unwrap_or(fallback)
}

/// The text that the test of `pat`, a pattern of `row`, is located at: the
/// pattern. The variables of an arm are bound after all its patterns have been
/// tested, but the source makes a variable visible to the text that follows it. A
/// test at a pattern that follows a variable of the arm would be at a text where
/// the variable is visible and not yet bound, so it is located at the patterns of
/// the arm instead, which start before every variable.
fn located<'db>(row: &MatchRow<'db>, pat: &SpannedPat<'db>) -> Span<'db> {
    let follows_a_variable = row
        .variables
        .iter()
        .any(|var| var.anchor() == pat.span.anchor() && var.end() <= pat.span.begin());
    if follows_a_variable {
        row.patterns
    } else {
        pat.span
    }
}

/// For each constructor of `layout`, the pattern its test is located at, as
/// [`first_serving_span`] defines it.
fn constructor_spans<'db>(
    layout: &AdtLayout<'db>,
    rows: &[MatchRow<'db>],
    fallback: Span<'db>,
) -> Vec<Span<'db>> {
    (0..layout.ctors.len())
        .map(|index| {
            first_serving_span(rows, fallback, |pat| {
                matches!(pat, MatrixPat::Con { ctor, .. }
                    if constructor_index(layout, ctor) == Some(index))
            })
        })
        .collect()
}

fn project_constructor_rows<'db>(
    test: &MatchColumn<'db>,
    layout: &AdtLayout<'db>,
    head_ctors: &[usize],
    rows: Vec<MatchRow<'db>>,
    include_default: bool,
) -> (Vec<Vec<MatchRow<'db>>>, Vec<MatchRow<'db>>) {
    let mut branch_rows = (0..head_ctors.len())
        .map(|_| Vec::new())
        .collect::<Vec<_>>();
    let mut default_rows = Vec::new();

    for row in rows {
        let (first, row_rest) = split_row(row);
        let SpannedPat { span, pat } = first;
        match pat {
            MatrixPat::Con {
                ctor: name, args, ..
            } => {
                let Some(index) = constructor_index(layout, &name) else {
                    continue;
                };
                let Some(branch) = head_ctors.iter().position(|candidate| *candidate == index)
                else {
                    continue;
                };
                branch_rows[branch].push(row_with_pats(row_rest, args));
            }
            MatrixPat::Var { var, .. } => {
                push_constructor_var_rows(
                    test,
                    layout,
                    head_ctors,
                    &mut branch_rows,
                    include_default.then_some(&mut default_rows),
                    row_rest,
                    var,
                );
            }
            MatrixPat::Wildcard | MatrixPat::Error => {
                push_constructor_wildcard_rows(
                    layout,
                    head_ctors,
                    &mut branch_rows,
                    include_default.then_some(&mut default_rows),
                    row_rest,
                    span,
                );
            }
            MatrixPat::Tuple { .. } | MatrixPat::Lit { .. } | MatrixPat::ComptimeLabel => {}
        }
    }

    (branch_rows, default_rows)
}

fn push_constructor_var_rows<'db>(
    test: &MatchColumn<'db>,
    layout: &AdtLayout<'db>,
    head_ctors: &[usize],
    branch_rows: &mut [Vec<MatchRow<'db>>],
    default_rows: Option<&mut Vec<MatchRow<'db>>>,
    row_rest: MatchRow<'db>,
    var: PatVar<'db>,
) {
    for (branch, index) in head_ctors.iter().copied().enumerate() {
        let count = layout.ctors[index].fields.len();
        branch_rows[branch].push(row_with_binding_and_wildcards(
            row_rest.clone(),
            var.clone(),
            test.occurrence.clone(),
            count,
            var.span,
        ));
    }
    if let Some(default_rows) = default_rows {
        let mut row = row_rest;
        row.bindings.push((var, test.occurrence.clone()));
        default_rows.push(row);
    }
}

fn push_constructor_wildcard_rows<'db>(
    layout: &AdtLayout<'db>,
    head_ctors: &[usize],
    branch_rows: &mut [Vec<MatchRow<'db>>],
    default_rows: Option<&mut Vec<MatchRow<'db>>>,
    row_rest: MatchRow<'db>,
    span: Span<'db>,
) {
    for (branch, index) in head_ctors.iter().copied().enumerate() {
        let count = layout.ctors[index].fields.len();
        branch_rows[branch].push(row_with_wildcards(row_rest.clone(), count, span));
    }
    if let Some(default_rows) = default_rows {
        default_rows.push(row_rest);
    }
}

fn project_atomic_rows<'db>(
    test: &MatchColumn<'db>,
    head_lits: &[LitKind],
    rows: Vec<MatchRow<'db>>,
) -> (Vec<Vec<MatchRow<'db>>>, Vec<MatchRow<'db>>) {
    let mut branch_rows = (0..head_lits.len()).map(|_| Vec::new()).collect::<Vec<_>>();
    let mut default_rows = Vec::new();

    for row in rows {
        let (first, row_rest) = split_row(row);
        match first.pat {
            MatrixPat::Lit { lit: candidate, .. } => {
                if let Some(branch) = head_lits.iter().position(|lit| lit == &candidate) {
                    branch_rows[branch].push(row_rest);
                }
            }
            MatrixPat::Var { var, .. } => {
                let mut row_rest = row_rest;
                row_rest.bindings.push((var, test.occurrence.clone()));
                push_projected_row(row_rest, &mut branch_rows, Some(&mut default_rows));
            }
            MatrixPat::Wildcard | MatrixPat::Error => {
                push_projected_row(row_rest, &mut branch_rows, Some(&mut default_rows));
            }
            MatrixPat::Con { .. } | MatrixPat::Tuple { .. } | MatrixPat::ComptimeLabel => {}
        }
    }

    (branch_rows, default_rows)
}

fn push_projected_row<'db>(
    row: MatchRow<'db>,
    branch_rows: &mut [Vec<MatchRow<'db>>],
    default_rows: Option<&mut Vec<MatchRow<'db>>>,
) {
    let Some((last_branch, prefix_branches)) = branch_rows.split_last_mut() else {
        if let Some(default_rows) = default_rows {
            default_rows.push(row);
        }
        return;
    };
    for branch in prefix_branches {
        branch.push(row.clone());
    }
    if let Some(default_rows) = default_rows {
        last_branch.push(row.clone());
        default_rows.push(row);
    } else {
        last_branch.push(row);
    }
}

fn default_rows<'db>(
    occurrence: Occurrence,
    rows: Vec<MatchRow<'db>>,
    columns: Vec<MatchColumn<'db>>,
) -> (Vec<MatchRow<'db>>, Vec<MatchColumn<'db>>) {
    let rows = rows
        .into_iter()
        .filter_map(|row| {
            let (first, mut row) = split_row(row);
            match first.pat {
                MatrixPat::Var { var, .. } => {
                    row.bindings.push((var, occurrence.clone()));
                    Some(row)
                }
                MatrixPat::Wildcard | MatrixPat::Error => Some(row),
                MatrixPat::Lit { .. }
                | MatrixPat::Con { .. }
                | MatrixPat::Tuple { .. }
                | MatrixPat::ComptimeLabel => None,
            }
        })
        .collect();
    (rows, columns)
}

fn head_constructor_indices<'db>(
    layout: Option<&AdtLayout<'db>>,
    first_col: &[&MatrixPat<'db>],
) -> Vec<usize> {
    let Some(layout) = layout else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for pat in first_col {
        let MatrixPat::Con { ctor, .. } = pat else {
            continue;
        };
        let Some(index) = constructor_index(layout, ctor) else {
            continue;
        };
        if !out.contains(&index) {
            out.push(index);
        }
    }
    out
}

fn head_literals(first_col: &[&MatrixPat<'_>]) -> Vec<LitKind> {
    let mut out = Vec::new();
    for pat in first_col {
        let MatrixPat::Lit { lit, .. } = pat else {
            continue;
        };
        if !matches!(lit, LitKind::Number(_) | LitKind::Hex(_)) {
            continue;
        }
        if !out.contains(lit) {
            out.push(lit.clone());
        }
    }
    out
}

fn hull_lit_pat(lit: &LitKind) -> PatKind {
    match lit {
        LitKind::Number(value) | LitKind::Hex(value) => PatKind::IntLit(wrap_lit_text(value)),
        LitKind::String(_) | LitKind::Error => PatKind::Wildcard,
    }
}

fn wrap_word_lit_kind(lit: &LitKind) -> LitKind {
    match lit {
        LitKind::Number(value) | LitKind::Hex(value) => {
            LitKind::Number(canonical_word_literal(value).unwrap_or_else(|_| wrap_lit_text(value)))
        }
        LitKind::String(_) | LitKind::Error => lit.clone(),
    }
}

pub(super) fn wrap_lit_text(value: &str) -> String {
    wrap_word_literal(value).unwrap_or_else(|_| value.to_owned())
}

fn child_columns<'db>(
    occurrence: &Occurrence,
    fields: &[SemTy<'db>],
    span: Span<'db>,
) -> Vec<MatchColumn<'db>> {
    fields
        .iter()
        .enumerate()
        .map(|(index, ty)| {
            let mut child = occurrence.0.clone();
            child.push(index);
            MatchColumn {
                occurrence: Occurrence(child),
                ty: *ty,
                span,
            }
        })
        .collect()
}

pub(super) fn encode_constructor<'db>(
    span: Span<'db>,
    target: Ty<'db>,
    index: usize,
    arity: usize,
    payload: Expr<'db>,
) -> Expr<'db> {
    if arity <= 1 {
        let mut payload = payload;
        payload.ty = target;
        return payload;
    }
    if index == 0 {
        Expr {
            span,
            ty: target.clone(),
            kind: ExprKind::Inl {
                target,
                value: Box::new(payload),
            },
        }
    } else {
        let right = sum_right_ty(&target);
        let nested = encode_constructor(span, right, index - 1, arity - 1, payload);
        Expr {
            span,
            ty: target.clone(),
            kind: ExprKind::Inr {
                target,
                value: Box::new(nested),
            },
        }
    }
}

fn build_nested_sum_match<'db>(
    span: Span<'db>,
    scrutinee: Expr<'db>,
    target: Ty<'db>,
    branches: Vec<Branch<'db>>,
) -> Stmt<'db> {
    build_nested_sum_match_from_slice(span, scrutinee, target, &branches)
}

fn build_nested_sum_match_from_slice<'db>(
    span: Span<'db>,
    scrutinee: Expr<'db>,
    target: Ty<'db>,
    branches: &[Branch<'db>],
) -> Stmt<'db> {
    match branches {
        [] => Stmt {
            span,
            kind: StmtKind::Revert("empty branch list".to_owned()),
        },
        [branch] => Stmt {
            span,
            kind: StmtKind::Block(branch.body.clone()),
        },
        [left, rest @ ..] => {
            let right_ty = sum_right_ty(&target);
            let right_binder = rest
                .first()
                .map(|branch| branch.binder.clone())
                .unwrap_or_else(|| "$alt".to_owned());
            // The test for the left constructor is located at its pattern. The
            // alternative for the rest is entered when that test fails. When the
            // rest is one constructor, its test decides for that constructor and
            // is located at its pattern. When it is several, the test decides
            // for none of them (the tests inside the rest tell them apart, each
            // at its own pattern), so it stays at the pattern whose test failed.
            let rest_span = match rest {
                [only] => only.span,
                _ => left.span,
            };
            let right_expr = Expr::var(rest_span, right_binder.clone(), right_ty.clone());
            let rest_stmt =
                build_nested_sum_match_from_slice(rest_span, right_expr, right_ty, rest);
            Stmt {
                span,
                kind: StmtKind::Match {
                    target,
                    scrutinee,
                    alts: vec![
                        Alt {
                            span: left.span,
                            pat: Pat {
                                span: left.span,
                                kind: PatKind::Con(Con::Inl),
                            },
                            binder: left.binder.clone().into(),
                            body: left.body.clone(),
                        },
                        Alt {
                            span: rest_span,
                            pat: Pat {
                                span: rest_span,
                                kind: PatKind::Con(Con::Inr),
                            },
                            binder: right_binder.into(),
                            body: vec![rest_stmt],
                        },
                    ],
                    condition: Default::default(),
                },
            }
        }
    }
}

pub(super) fn constructor_name_matches(actual: &str, adt: &str, ctor: &str) -> bool {
    actual == ctor || actual == format!("{adt}_{ctor}") || actual.ends_with(&format!("_{ctor}"))
}

pub(super) fn constructor_index(layout: &AdtLayout<'_>, actual: &str) -> Option<usize> {
    let names = layout
        .ctors
        .iter()
        .map(|ctor| ctor.name.as_str())
        .collect::<Vec<_>>();
    constructor_index_from_names(actual, &layout.name, &names)
}

fn constructor_index_from_names(actual: &str, adt: &str, ctors: &[&str]) -> Option<usize> {
    // Lowering names a constructor `{Adt}_{Ctor}`. That spelling is tried on
    // every constructor before a bare name is: in `enum T { T_A, A }` the
    // reference `T_A` is `T.A`, not the constructor called `T_A`.
    ctors
        .iter()
        .position(|ctor| actual == format!("{adt}_{ctor}"))
        .or_else(|| ctors.iter().position(|ctor| actual == *ctor))
        .or_else(|| {
            ctors
                .iter()
                .position(|ctor| actual.ends_with(&format!("_{ctor}")))
        })
}

fn source_constructor_comment(name: &str) -> String {
    name.rsplit('_').next().unwrap_or(name).to_owned()
}

#[cfg(test)]
mod tests {
    use super::constructor_index_from_names;

    #[test]
    fn constructor_lookup_prefers_full_names_over_suffixes() {
        assert_eq!(
            constructor_index_from_names("T_B_A", "T", &["A", "B_A"]),
            Some(1)
        );
    }

    #[test]
    fn constructor_lookup_prefers_qualified_names_over_bare_names() {
        // `T.A` and `T.T_A` lower to `T_A` and `T_T_A`.
        let ctors = ["T_A", "A"];
        assert_eq!(constructor_index_from_names("T_A", "T", &ctors), Some(1));
        assert_eq!(constructor_index_from_names("T_T_A", "T", &ctors), Some(0));
        assert_eq!(
            constructor_index_from_names("T_A", "T", &["A", "T_A"]),
            Some(0)
        );
    }
}
