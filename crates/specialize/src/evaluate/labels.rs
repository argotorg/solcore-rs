//! Match arms whose label evaluates to a pattern of an earlier arm.
//!
//! A label (a literal at a type with an `Int` impl, or a `comptime`
//! expression) is evaluated at compile time and matched as the pattern of its
//! value. Two labels spelled differently can evaluate to the same pattern, so
//! the type checker, which sees the spelling, cannot tell that the later arm
//! is never selected. The evaluator warns of it once per arm, whatever the
//! instances that reach it.
//!
//! For the same reason the type checker leaves the exhaustiveness of a match
//! with a label to the evaluator, which checks it once per match after the
//! labels are evaluated (`coverage.rs`).

use hir::{ast::function::LitKind, span::Span};
use hir_ty::{BuiltinTyCtor, Db};

use super::{
    CEnv, VEnv,
    core::Evaluator,
    coverage::missing_case,
    erasure::{integer_literal_text, ty_is_builtin},
    value::BigInt,
};
use crate::{
    ir::{MonoArm, MonoExpr, MonoExprArm, MonoExprKind, MonoPat, MonoPatKind},
    specialize::{SpecializeDiagnostic, SpecializeDiagnosticKind},
};

/// Where a match is: its own span, the key that its instances share, and its
/// first scrutinee's.
pub(super) type MatchAt<'db> = (Span<'db>, Option<Span<'db>>);

impl<'db> Evaluator<'db> {
    /// Evaluates the labels of a statement match's arms and warns of an arm
    /// whose evaluated row an earlier arm's row matches.
    pub(super) fn eval_match_arm_labels(
        &mut self,
        env: &VEnv<'db>,
        comptime_env: &CEnv,
        at: MatchAt<'db>,
        arms: Vec<MonoArm<'db>>,
    ) -> Vec<MonoArm<'db>> {
        let written = arms
            .iter()
            .any(|arm| arm.pats.iter().any(has_label))
            .then(|| arms.iter().map(|arm| arm.pats.clone()).collect::<Vec<_>>());
        let arms = arms
            .into_iter()
            .map(|arm| self.eval_arm_labels(env, comptime_env, arm))
            .collect::<Vec<_>>();
        if let Some(written) = written {
            let evaluated = arms
                .iter()
                .map(|arm| (arm.span, arm.pats.clone()))
                .collect::<Vec<_>>();
            self.check_label_arms(at, &written, &evaluated);
        }
        arms
    }

    /// As [`Self::eval_match_arm_labels`], for a match expression's arms.
    pub(super) fn eval_match_expr_arm_labels(
        &mut self,
        env: &VEnv<'db>,
        comptime_env: &CEnv,
        at: MatchAt<'db>,
        arms: Vec<MonoExprArm<'db>>,
    ) -> Vec<MonoExprArm<'db>> {
        let written = arms.iter().any(|arm| has_label(&arm.pat)).then(|| {
            arms.iter()
                .map(|arm| vec![arm.pat.clone()])
                .collect::<Vec<_>>()
        });
        let arms = arms
            .into_iter()
            .map(|arm| self.eval_expr_arm_labels(env, comptime_env, arm))
            .collect::<Vec<_>>();
        if let Some(written) = written {
            let evaluated = arms
                .iter()
                .map(|arm| (arm.span, vec![arm.pat.clone()]))
                .collect::<Vec<_>>();
            self.check_label_arms(at, &written, &evaluated);
        }
        arms
    }

    fn check_label_arms(
        &mut self,
        at: MatchAt<'db>,
        written: &[Vec<MonoPat<'db>>],
        evaluated: &[(Span<'db>, Vec<MonoPat<'db>>)],
    ) {
        self.check_label_match_coverage(at, evaluated);
        // The type checker already reports an arm that an earlier arm covers
        // as written (SC0303), literal labels compared by their spelling; a
        // `comptime` label stops its analysis of the whole match.
        let checked_as_written = written.iter().flatten().all(only_literal_labels);
        for (index, (span, row)) in evaluated.iter().enumerate() {
            if !written[index].iter().any(has_label) || self.warned_label_arms.contains(span) {
                continue;
            }
            let Some((earlier, _)) = evaluated[..index]
                .iter()
                .find(|(_, earlier)| row_covers(self.db, earlier, row, false))
            else {
                continue;
            };
            if checked_as_written
                && written[..index]
                    .iter()
                    .any(|earlier| row_covers(self.db, earlier, &written[index], true))
            {
                continue;
            }
            self.warned_label_arms.insert(*span);
            self.label_diagnostics.push(SpecializeDiagnostic {
                kind: SpecializeDiagnosticKind::UnreachableLabelArm { earlier: *earlier },
                span: Some(*span),
            });
        }
    }

    /// Reports a match whose evaluated rows do not cover the scrutinee's
    /// type, once per match. With labels only at concrete types, every
    /// instance of the match gives the same answer.
    fn check_label_match_coverage(
        &mut self,
        (match_span, scrutinee_span): MatchAt<'db>,
        evaluated: &[(Span<'db>, Vec<MonoPat<'db>>)],
    ) {
        let Some((_, first)) = evaluated.first() else {
            return;
        };
        if !self.checked_label_matches.insert(match_span) {
            return;
        }
        // The diagnostic points at the first scrutinee, as the type
        // checker's does, unless inlining put a caller's argument there.
        let span = scrutinee_span
            .filter(|scrutinee| {
                scrutinee.anchor() == match_span.anchor()
                    && match_span.begin() <= scrutinee.begin()
                    && scrutinee.end() <= match_span.end()
            })
            .unwrap_or(match_span);
        let tys = first.iter().map(|pat| pat.ty.ty()).collect::<Vec<_>>();
        let rows = evaluated
            .iter()
            .map(|(_, row)| row.clone())
            .collect::<Vec<_>>();
        if let Some(missing) = missing_case(self.db, &tys, &rows) {
            self.label_diagnostics.push(SpecializeDiagnostic {
                kind: SpecializeDiagnosticKind::NonExhaustiveMatch { missing },
                span: Some(span),
            });
        }
    }

    /// Labels' diagnostics are kept apart from the evaluation's, whose
    /// discarded attempts truncate them, and appended once at the end.
    pub(super) fn flush_label_diagnostics(&mut self) {
        let diagnostics = std::mem::take(&mut self.label_diagnostics);
        self.diagnostics.extend(diagnostics);
    }
}

fn has_label(pat: &MonoPat<'_>) -> bool {
    match &pat.kind {
        MonoPatKind::ComptimeLabel(_) => true,
        MonoPatKind::Con { args, .. } => args.iter().any(has_label),
        MonoPatKind::Tuple(elems) => elems.iter().any(has_label),
        MonoPatKind::Wildcard | MonoPatKind::Var(_) | MonoPatKind::Lit(_) | MonoPatKind::Error => {
            false
        }
    }
}

fn only_literal_labels(pat: &MonoPat<'_>) -> bool {
    match &pat.kind {
        MonoPatKind::ComptimeLabel(expr) => label_literal(expr).is_some(),
        MonoPatKind::Con { args, .. } => args.iter().all(only_literal_labels),
        MonoPatKind::Tuple(elems) => elems.iter().all(only_literal_labels),
        MonoPatKind::Wildcard | MonoPatKind::Var(_) | MonoPatKind::Lit(_) | MonoPatKind::Error => {
            true
        }
    }
}

/// The literal a literal label converts: the label is `Int.fromInteger` of it.
fn label_literal(expr: &MonoExpr<'_>) -> Option<String> {
    match &expr.kind {
        MonoExprKind::Call { args, .. } => match args.as_slice() {
            [arg] => integer_literal_text(arg),
            _ => None,
        },
        MonoExprKind::TypeAnnot { expr, .. } => label_literal(expr),
        _ => None,
    }
}

fn row_covers<'db>(
    db: &'db dyn Db,
    earlier: &[MonoPat<'db>],
    later: &[MonoPat<'db>],
    as_written: bool,
) -> bool {
    earlier.len() == later.len()
        && earlier
            .iter()
            .zip(later)
            .all(|(earlier, later)| covers(db, earlier, later, as_written))
}

/// Whether every value `later` matches is matched by `earlier`. As written, a
/// literal label matches what a label with the same spelling matches.
fn covers<'db>(
    db: &'db dyn Db,
    earlier: &MonoPat<'db>,
    later: &MonoPat<'db>,
    as_written: bool,
) -> bool {
    match (&earlier.kind, &later.kind) {
        (MonoPatKind::Wildcard | MonoPatKind::Var(_), _) => true,
        (MonoPatKind::Lit(lhs), MonoPatKind::Lit(rhs)) => lit_eq(db, earlier, lhs, rhs),
        (
            MonoPatKind::Con {
                ctor: lhs,
                args: lhs_args,
            },
            MonoPatKind::Con {
                ctor: rhs,
                args: rhs_args,
            },
        ) => lhs.name == rhs.name && row_covers(db, lhs_args, rhs_args, as_written),
        (MonoPatKind::Tuple(lhs), MonoPatKind::Tuple(rhs)) => row_covers(db, lhs, rhs, as_written),
        (MonoPatKind::ComptimeLabel(lhs), MonoPatKind::ComptimeLabel(rhs)) if as_written => {
            label_literal(lhs).is_some_and(|lhs| label_literal(rhs) == Some(lhs))
        }
        _ => false,
    }
}

/// Literal patterns are equal by value: at `integer` exactly, at any other
/// type as 256-bit words.
fn lit_eq<'db>(db: &'db dyn Db, pat: &MonoPat<'db>, lhs: &LitKind, rhs: &LitKind) -> bool {
    let value = |lit: &LitKind| match lit {
        LitKind::Number(text) => BigInt::from_decimal_str(text),
        LitKind::Hex(text) => BigInt::from_hex_str(text),
        LitKind::String(_) | LitKind::Error => None,
    };
    match (value(lhs), value(rhs)) {
        (Some(lhs), Some(rhs)) if ty_is_builtin(db, pat.ty.ty(), BuiltinTyCtor::Integer) => {
            lhs == rhs
        }
        (Some(lhs), Some(rhs)) => lhs.mod_word() == rhs.mod_word(),
        _ => matches!((lhs, rhs), (LitKind::String(lhs), LitKind::String(rhs)) if lhs == rhs),
    }
}
