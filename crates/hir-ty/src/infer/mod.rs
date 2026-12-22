//! Ephemeral type inference over HIR bodies.

use std::marker::PhantomData;

use ena::unify::{InPlaceUnificationTable, NoError, UnifyKey, UnifyValue};
use hir::{
    Db as HirDb,
    anchor::{DefId, DefKind, Disambiguator},
    arena::Id,
    ast::{
        function::{
            AssignOp, BinOp, Expr, ExprKind, FuncBody, FuncParam, FuncSig, LitKind, MatchArm, Pat,
            PatKind, Stmt, StmtKind, UnOp, YulExpr, YulExprKind, YulLitKind, YulStmt, YulStmtKind,
        },
        item::{
            AdtCtor, AdtDef, ClassDef, ContractDef, ContractItem, FieldDef, FuncKind, FunctionDef,
            Item, Module, TypeAlias,
        },
        ty::{TypeRef, TypeRefKind},
    },
    diag::{AnyDiagnostic, Diagnostic, DiagnosticCode, LabelSpan, sort_dedup_query_diagnostics},
    nameres as hir_nameres,
    span::{Span, Spanned},
};
use matchcov::{
    Arm as CoverageArm, ConstructorFields, ConstructorOracle, ConstructorSpace, Exhaustiveness,
    Reachability, UnreachableReason, Witness as CoverageWitness,
};
use nameres::{LibraryId, ModuleId, module_id_from_key, module_key_for_path};
use parser::{parse_diagnostics, parse_file_to_hir};
use rustc_hash::{FxHashMap, FxHashSet};
use tracing::field;

use crate::{
    BinderEnv, BodyDesugarView, BodyPreTypeckDesugarPlan, BoolUnitSumView, BuiltinClassId,
    BuiltinTyCtor, ClassId, Db, LoweredFunction, Pred, PredKind, ProductShape, QualTy,
    SourceOrigin, Ty, TyCtor, TyKind, TyScheme, TypeLowering, TypeLoweringDiagnostic, UserTyCtor,
    UserTyCtorKind,
    alias::{AliasError, AliasNormalizer, AliasType, AliasTypeKind},
    builtin_scheme, canonical_goal_with_allowed, class_method_type_vars,
    contract::{module_contract_diagnostics, module_manual_generic_abi_diagnostics},
    coverage::{BuiltinCoverageCtor, CoverageCtor, CoverageHead, CoveragePat},
    solver::{
        DerivedClauseKind, Evidence, Solution, Substitution, TraitEnvId,
        instance_soundness_diagnostics, solve_report, solver_answer_is_closed_over_goal,
    },
    trait_env_with_givens, type_alias_normalization_errors,
};

mod comptime;
mod coverage_adapter;
mod ctx;
mod data_recursion;
mod definite_assignment;
mod desugar_view;
mod diagnostics;
mod expr;
mod lookup;
mod member_write;
mod obligations;
mod origin;
mod pattern;
mod schemes;
mod stmt;
mod storage;
mod table;
mod unify;
mod yul;

#[cfg(test)]
mod tests;

use self::{
    comptime::*, ctx::*, data_recursion::*, desugar_view::*, diagnostics::*, lookup::*,
    obligations::*, origin::*, schemes::*,
};
pub use member_write::{MemberProjection, MemberWrite, MemberWriteValue};
pub(crate) use schemes::class_method_scheme_in_hir_module;

pub use self::{
    ctx::{body_ty_diagnostics, infer_body},
    diagnostics::{
        CalleeDiagnostic, ComptimeBindingOrigin, ParameterDiagnostic, TypeckDiagnostic,
        ValueNamespace, ValuePosition,
    },
    schemes::{
        adt_ctor_scheme, check_module_types, class_method_scheme, field_scheme, function_scheme,
        lower_normalized_function_with_inferred_signature, module_typeck_diagnostics,
        reachable_typeck_diagnostics,
    },
    table::{InferTable, InferTy, Instantiated, TyVid, UnifyError, VarValue},
};

/// Returns the logical argument list for bare-identifier UFCS calls.
///
/// Name resolution records `receiver.method(args)` as a class-method resolution
/// on the callee while preserving the bare receiver identifier's value
/// resolution (contract field, local binding, or function parameter). The
/// class-method scheme still contains the receiver parameter, so downstream
/// consumers must prepend that identifier exactly once. Namespace-qualified
/// calls and non-identifier receivers retain their source argument list.
fn ufcs_logical_args<'db>(
    db: &'db dyn Db,
    expr_resolutions: &FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), hir_nameres::Resolution<'db>>,
    body: FuncBody<'db>,
    callee: Id<Expr<'db>>,
    args: &[Id<Expr<'db>>],
) -> Vec<Id<Expr<'db>>> {
    let Some(receiver) = ufcs_receiver(db, expr_resolutions, body, callee) else {
        return args.to_vec();
    };

    std::iter::once(receiver)
        .chain(args.iter().copied())
        .collect()
}

fn ufcs_receiver<'db>(
    db: &'db dyn Db,
    expr_resolutions: &FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), hir_nameres::Resolution<'db>>,
    body: FuncBody<'db>,
    callee: Id<Expr<'db>>,
) -> Option<Id<Expr<'db>>> {
    let ExprKind::Field { base, .. } = &body.exprs(db).get(callee).kind else {
        return None;
    };
    // A deferred interface method is a class method once inference picks the
    // interface, so its receiver is the first argument either way.
    if !matches!(
        expr_resolutions.get(&(body, callee)),
        Some(
            hir_nameres::Resolution::ClassMethod { .. }
                | hir_nameres::Resolution::MethodDeferred { .. }
        )
    ) {
        return None;
    }
    // A named receiver must denote a value; any other expression is one.
    if matches!(body.exprs(db).get(*base).kind, ExprKind::Ident(_))
        && !matches!(
            expr_resolutions.get(&(body, *base)),
            Some(
                hir_nameres::Resolution::Field(_)
                    | hir_nameres::Resolution::Param(_)
                    | hir_nameres::Resolution::Local(
                        hir_nameres::LocalBinding::Let { .. }
                            | hir_nameres::LocalBinding::Pattern { .. }
                    )
            )
        )
    {
        return None;
    }

    Some(*base)
}

fn is_ufcs_call<'db>(
    db: &'db dyn Db,
    expr_resolutions: &FxHashMap<(FuncBody<'db>, Id<Expr<'db>>), hir_nameres::Resolution<'db>>,
    body: FuncBody<'db>,
    callee: Id<Expr<'db>>,
) -> bool {
    ufcs_receiver(db, expr_resolutions, body, callee).is_some()
}

/// Type-checking context for one body inference query.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct BodyTyContext<'db> {
    /// HIR module containing the root body.
    pub module: Module<'db>,
    /// Driver module id used to resolve imported definition schemes.
    pub entry_module: Option<ModuleId<'db>>,
    /// Nameres result for the body and any lambdas nested inside it.
    pub name_resolution: hir_nameres::BodyResolutionMap<'db>,
    /// Type variables visible in this body.
    pub type_vars: Vec<hir_nameres::TypeVarBinding<'db>>,
    /// Parameter names in source order for Yul/assembly SAIL references.
    pub param_names: Vec<String>,
    /// Parameter types in source order for the root body.
    pub params: Vec<Ty<'db>>,
    /// Expected return type for the root body, when known from a signature.
    pub ret: Option<Ty<'db>>,
    /// Source spelling for the expected return type, when it comes from user syntax.
    pub ret_display: Option<String>,
    /// Trait environment used to solve deferred class obligations.
    pub trait_env: Option<TraitEnvId<'db>>,
    /// Imported data types whose constructors are only partially visible.
    pub partial_data: Vec<(String, Vec<String>)>,
    /// Pre-typecheck desugar facts for the root body and nested lambda bodies.
    pub pre_typeck_desugar: Vec<BodyPreTypeckDesugarPlan<'db>>,
}

/// Scheme for a resolved ADT constructor.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct AdtCtorScheme<'db> {
    /// Owning ADT definition.
    pub ty: DefId<'db>,
    /// Constructor index in the owning ADT.
    pub index: hir_nameres::CtorIndex,
    /// Constructor leaf name.
    pub name: String,
    /// Polymorphic constructor scheme.
    pub scheme: TyScheme<'db>,
}

/// Ground type assigned to an expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct ExprTy<'db> {
    /// Body containing the expression.
    pub body: FuncBody<'db>,
    /// Expression ID.
    pub expr: Id<Expr<'db>>,
    /// Ground type or `Ty::unknown`.
    pub ty: Ty<'db>,
}

/// A named function's type arguments at one reference.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct FunctionInstantiation<'db> {
    /// Body containing the reference.
    pub body: FuncBody<'db>,
    /// Callee, operator or function-value expression.
    pub expr: Id<Expr<'db>>,
    /// Definition whose scheme was instantiated.
    pub function: DefId<'db>,
    /// Solved type arguments in scheme binder order.
    pub type_args: Vec<Ty<'db>>,
}

/// Ground type assigned to a pattern.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct PatTy<'db> {
    /// Body containing the pattern.
    pub body: FuncBody<'db>,
    /// Pattern ID.
    pub pat: Id<Pat<'db>>,
    /// Ground type or `Ty::unknown`.
    pub ty: Ty<'db>,
}

/// Ground type assigned to a let binding.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct LetTy<'db> {
    /// Body containing the let statement.
    pub body: FuncBody<'db>,
    /// Let statement ID.
    pub stmt: Id<Stmt<'db>>,
    /// Ground type or `Ty::unknown`.
    pub ty: Ty<'db>,
}

/// Source of a deferred obligation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum ObligationSource<'db> {
    /// Obligation created by an integer literal.
    IntegerLiteral {
        /// Body containing the literal.
        body: FuncBody<'db>,
        /// Literal expression.
        expr: Id<Expr<'db>>,
    },
    /// Obligation created by an implicit string-literal conversion.
    StringCoercion {
        /// Body containing the literal or `concatLit` call.
        body: FuncBody<'db>,
        /// Expression being converted.
        expr: Id<Expr<'db>>,
    },
    /// Obligation instantiated from a scheme.
    Scheme,
    /// Obligation instantiated from a named function used as a value.
    FunctionValue {
        /// Body containing the function expression.
        body: FuncBody<'db>,
        /// Expression that resolved to the function.
        expr: Id<Expr<'db>>,
        /// Function whose scheme was instantiated.
        function: DefId<'db>,
    },
    /// Obligation instantiated while typing a call callee.
    CallSite {
        /// Body containing the call.
        body: FuncBody<'db>,
        /// Call expression.
        call_expr: Id<Expr<'db>>,
        /// Expression used as the callee.
        callee_expr: Id<Expr<'db>>,
        /// Resolved callee identity.
        callee: CallSiteCallee<'db>,
    },
    /// Obligation instantiated from a class-method expression.
    ClassMethod {
        /// Body containing the class-method expression.
        body: FuncBody<'db>,
        /// Expression that resolved to the class method.
        expr: Id<Expr<'db>>,
    },
    /// Write capability requested by an assignment to a storage place.
    StorageWrite {
        /// Body containing the assignment.
        body: FuncBody<'db>,
        /// The destination, used to locate a missing writer.
        place: Id<Expr<'db>>,
        /// The value whose type the writer can determine.
        value: Id<Expr<'db>>,
    },
    /// Obligation created by an integer literal pattern.
    IntegerLiteralPattern {
        /// Body containing the literal pattern.
        body: FuncBody<'db>,
        /// Literal pattern.
        pat: Id<Pat<'db>>,
    },
}

/// Resolved callable identity attached to a call-site obligation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum CallSiteCallee<'db> {
    /// User function or method.
    Function(DefId<'db>),
    /// Lambda closure value synthesized by inference.
    Closure(DefId<'db>),
    /// Callable value invoked through the builtin `invokable` class.
    Invokable,
    /// Contract field used as a callable value.
    Field(hir_nameres::FieldId<'db>),
    /// Algebraic data constructor.
    AdtCtor {
        /// Owning ADT.
        ty: DefId<'db>,
        /// Constructor index.
        index: hir_nameres::CtorIndex,
    },
    /// Class method.
    ClassMethod {
        /// Owning class.
        class: DefId<'db>,
        /// Method name.
        name: String,
    },
    /// Builtin callable.
    Builtin(hir_nameres::BuiltinKind),
}

/// Deferred class obligation published by inference.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DeferredObligation<'db> {
    /// Predicate that remains for the future solver.
    pub pred: Pred<'db>,
    /// Origin of this obligation.
    pub source: ObligationSource<'db>,
}

/// Evidence recorded for a solved deferred obligation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct ObligationEvidence<'db> {
    /// Index into [`InferenceResult::obligations`].
    pub obligation: usize,
    /// Solver evidence for the obligation.
    pub evidence: Evidence<'db>,
}

/// Evidence addressable by the expression that triggered a constrained call.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct CallSiteEvidence<'db> {
    /// Body containing the call.
    pub body: FuncBody<'db>,
    /// Call expression.
    pub call_expr: Id<Expr<'db>>,
    /// Expression used as the callee.
    pub callee_expr: Id<Expr<'db>>,
    /// Resolved callee identity.
    pub callee: CallSiteCallee<'db>,
    /// Index into [`InferenceResult::obligations`].
    pub obligation: usize,
    /// Solver evidence for the call-site obligation.
    pub evidence: Evidence<'db>,
}

/// Deferred comptime check that must be validated after specialization.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct ComptimeObligation<'db> {
    /// Body containing the expression that must be comptime.
    pub body: FuncBody<'db>,
    /// Expression that must reduce to a comptime value.
    pub expr: Id<Expr<'db>>,
    /// Obligation origin.
    pub kind: ComptimeObligationKind<'db>,
}

/// Source of a deferred comptime obligation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum ComptimeObligationKind<'db> {
    /// Initializer of a comptime or comptime-only (`integer`/`string`) let binding.
    LetInit {
        /// Let statement.
        stmt: Id<Stmt<'db>>,
        /// Binding name.
        name: String,
    },
    /// Return expression of a `-> comptime` body or a comptime-only return type.
    Return {
        /// Function or lambda context.
        context: String,
    },
    /// Argument passed to a comptime parameter.
    CallParam {
        /// Call expression.
        call_expr: Id<Expr<'db>>,
        /// Callee expression.
        callee_expr: Id<Expr<'db>>,
        /// Callable display name.
        function: String,
        /// Parameter display name.
        param: String,
    },
    /// Expression label in a `comptime` match pattern.
    PatternLabel {
        /// Pattern containing the label.
        pat: Id<Pat<'db>>,
    },
}

/// Body inference result.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct InferenceResult<'db> {
    /// Generalized function type inferred for the root body.
    pub root_scheme: TyScheme<'db>,
    /// Expression type table.
    pub expr_tys: Vec<ExprTy<'db>>,
    /// Field writes on struct values rooted at lexical binders.
    pub member_writes: Vec<MemberWrite<'db>>,
    /// Instantiations of polymorphic named functions at their references.
    pub function_instantiations: Vec<FunctionInstantiation<'db>>,
    /// Callable signatures for inferred nominal closure types. Their identities
    /// remain nominal during trait selection; backends use these signatures to
    /// lower the original lambda body and parameters.
    pub closure_tys: Vec<(DefId<'db>, Ty<'db>)>,
    /// Pattern type table.
    pub pat_tys: Vec<PatTy<'db>>,
    /// Expression names whose constructor identity required an expected type.
    /// These complete the `DotCtorDeferred` entries from name resolution.
    pub inferred_expr_resolutions: Vec<hir_nameres::BodyExprResolution<'db>>,
    /// Pattern names whose constructor identity required a scrutinee type.
    pub inferred_pat_resolutions: Vec<hir_nameres::BodyPatResolution<'db>>,
    /// Let binding type table.
    pub let_tys: Vec<LetTy<'db>>,
    /// Deferred obligations that the future solver must resolve.
    pub obligations: Vec<DeferredObligation<'db>>,
    /// Evidence for obligations solved by the trait solver.
    pub obligation_evidence: Vec<ObligationEvidence<'db>>,
    /// Evidence indexed by constrained call expression.
    pub call_site_evidence: Vec<CallSiteEvidence<'db>>,
    /// Deferred comptime checks for the backend/specializer.
    pub comptime_obligations: Vec<ComptimeObligation<'db>>,
    /// Type-checking diagnostics found while inferring this body.
    pub diagnostics: Vec<TypeckDiagnostic>,
}

/// Convenience lookups on an inference result.
pub trait InferResultExt<'db> {
    /// Returns the recorded type for `expr` in `body`.
    fn expr_ty(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> Option<Ty<'db>>;

    /// Returns the recorded type for `pat` in `body`.
    fn pat_ty(&self, body: FuncBody<'db>, pat: Id<Pat<'db>>) -> Option<Ty<'db>>;

    /// Returns the recorded type for a let statement in `body`.
    fn let_ty(&self, body: FuncBody<'db>, stmt: Id<Stmt<'db>>) -> Option<Ty<'db>>;
}

impl<'db> InferResultExt<'db> for InferenceResult<'db> {
    fn expr_ty(&self, body: FuncBody<'db>, expr: Id<Expr<'db>>) -> Option<Ty<'db>> {
        self.expr_tys
            .iter()
            .find(|entry| entry.body == body && entry.expr == expr)
            .map(|entry| entry.ty)
    }

    fn pat_ty(&self, body: FuncBody<'db>, pat: Id<Pat<'db>>) -> Option<Ty<'db>> {
        self.pat_tys
            .iter()
            .find(|entry| entry.body == body && entry.pat == pat)
            .map(|entry| entry.ty)
    }

    fn let_ty(&self, body: FuncBody<'db>, stmt: Id<Stmt<'db>>) -> Option<Ty<'db>> {
        self.let_tys
            .iter()
            .find(|entry| entry.body == body && entry.stmt == stmt)
            .map(|entry| entry.ty)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingObligation<'db> {
    class: ClassId<'db>,
    main: InferTy<'db>,
    args: Vec<InferTy<'db>>,
    source: ObligationSource<'db>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingEqualityError<'db> {
    source: ObligationSource<'db>,
    error: UnifyError<'db>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum InstantiatedPred<'db> {
    Obligation(PendingObligation<'db>),
    EqualityError(PendingEqualityError<'db>),
    None,
}

#[derive(Debug, Clone)]
struct PendingComptimeLet<'db> {
    body: FuncBody<'db>,
    stmt: Id<Stmt<'db>>,
    expr: Id<Expr<'db>>,
    name: String,
    declared: bool,
    ty: InferTy<'db>,
}

#[derive(Debug, Clone)]
struct DirectCallSite<'db> {
    call_expr: Id<Expr<'db>>,
    callee_expr: Id<Expr<'db>>,
    callee: Option<CallSiteCallee<'db>>,
}

#[derive(Debug, Clone)]
struct CallArgDiagnostic {
    callee: Option<CalleeDiagnostic>,
    param: ParameterDiagnostic,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ClosureSig<'db> {
    params: Vec<InferTy<'db>>,
    ret: InferTy<'db>,
}

enum DotCtorLookup<'db> {
    Match {
        ty: InferTy<'db>,
        constructor: ConstructorIdentity<'db>,
    },
    NoExpected,
    NoMatch,
    Hidden(hir_nameres::HiddenConstructor),
    Ambiguous(Vec<String>),
}

enum ConstructorIdentity<'db> {
    Adt {
        ty: DefId<'db>,
        index: hir_nameres::CtorIndex,
    },
    Builtin(hir_nameres::BuiltinKind),
}

impl<'db> ConstructorIdentity<'db> {
    fn resolution(&self) -> hir_nameres::Resolution<'db> {
        match self {
            Self::Adt { ty, index } => hir_nameres::Resolution::Ctor {
                ty: *ty,
                index: *index,
            },
            Self::Builtin(kind) => hir_nameres::Resolution::Builtin(*kind),
        }
    }

    fn callee(&self) -> CallSiteCallee<'db> {
        match self {
            Self::Adt { ty, index } => CallSiteCallee::AdtCtor {
                ty: *ty,
                index: *index,
            },
            Self::Builtin(kind) => CallSiteCallee::Builtin(*kind),
        }
    }
}

impl<'db> BodyTyContext<'db> {
    /// Creates a body type-checking context.
    pub fn new(
        module: Module<'db>,
        name_resolution: hir_nameres::BodyResolutionMap<'db>,
        type_vars: Vec<hir_nameres::TypeVarBinding<'db>>,
        params: Vec<Ty<'db>>,
        ret: Option<Ty<'db>>,
    ) -> Self {
        Self {
            module,
            entry_module: None,
            name_resolution,
            type_vars,
            param_names: Vec::new(),
            params,
            ret,
            ret_display: None,
            trait_env: None,
            partial_data: Vec::new(),
            pre_typeck_desugar: Vec::new(),
        }
    }

    /// Adds root parameter names to the context.
    pub fn with_param_names(mut self, param_names: Vec<String>) -> Self {
        self.param_names = param_names;
        self
    }

    /// Adds source spelling for the expected root return type.
    pub fn with_ret_display(mut self, ret_display: Option<String>) -> Self {
        self.ret_display = ret_display;
        self
    }

    /// Adds the driver module id used for imported scheme lookup.
    pub fn with_entry_module(mut self, module: ModuleId<'db>) -> Self {
        self.entry_module = Some(module);
        self
    }

    /// Adds the trait environment used to solve deferred obligations.
    pub fn with_trait_env(mut self, trait_env: TraitEnvId<'db>) -> Self {
        self.trait_env = Some(trait_env);
        self
    }

    /// Adds the partial imported data surface visible to this body.
    pub fn with_partial_data(mut self, partial_data: Vec<(String, Vec<String>)>) -> Self {
        self.partial_data = partial_data;
        self
    }

    /// Adds the pre-typecheck desugar facts used for this body inference.
    pub fn with_pre_typeck_desugar(
        mut self,
        pre_typeck_desugar: Vec<BodyPreTypeckDesugarPlan<'db>>,
    ) -> Self {
        self.pre_typeck_desugar = pre_typeck_desugar;
        self
    }
}
