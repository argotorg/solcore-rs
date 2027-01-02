//! Tabled type-class resolution.
//!
//! Class and instance declarations are lowered into Horn-style `ProgramClause`s
//! (`head :- conditions`) and interned into a per-module `TraitEnvId`. A class
//! goal is canonicalized (`canonicalize_goal`) and discharged by the shared
//! `tablesolve` proof-forest engine through Solcore's `TabledEngine` adapter.
//!
//! Solcore owns the language-specific operations exposed to `tablesolve`:
//! canonicalization, clause selection and matching, answer rebasing, evidence
//! construction, and answer identity. The library owns table allocation,
//! generator/consumer scheduling, duplicate suppression, and fixpoint
//! detection. Local givens, instances, superclass projections, and fallback
//! defaults retain their resolution order. Defaults supplied by applications
//! and external libraries take precedence over standard-library defaults.
//! A standard fallback remains available when needed for a finite proof.
//!
//! Logical discovery shares answers by substitution, clause origin, and local
//! given provenance. If different dictionaries share a logical answer, a
//! second pass retains dictionary identity while pruning lower-priority choices
//! justified by finite witnesses. A witness is safe in a consuming context when
//! its non-leaf dictionary roots cannot repeat an ancestor. Known type
//! instantiations are distinguished; open roots conservatively retain their
//! clause origins. Shared proof recipes answer finite-witness queries without
//! enumerating every prerequisite combination. This keeps necessary
//! recursive seeds inside cycles without multiplying dominated uses outside
//! them. All proofs of the same predicate from local givens, through any
//! given and any superclass path, identify one dictionary: coherence gives the
//! predicate a single impl once specialization fixes its types. Both passes
//! share the same work budget.
//!
//! Because repeated subgoals are shared within each pass, diamond-shaped constraint
//! graphs are resolved without the exponential blow-up of naive backtracking,
//! and cyclic instance dependencies saturate instead of diverging: re-entering
//! an in-progress subgoal only registers another consumer on its existing table
//! entry. A `DEFAULT_SOLVER_FUEL` bound is retained purely as a backstop for
//! constraint spaces that keep generating strictly larger types (which tabling
//! alone does not bound); cyclic and diamond goals terminate without consuming
//! it to exhaustion. Because fuel counts steps rather than their cost, the
//! engine also caps the answers of each table and the size of subgoals and
//! answer substitutions; reaching a cap is reported as fuel exhaustion.
//!
//! The tabling strategy follows Selsam, Ullrich & de Moura, "Tabled Typeclass
//! Resolution" (<https://arxiv.org/abs/2001.04301>).
//!
//! Instance soundness (the coverage, Patterson, and bounded-variable
//! conditions) is checked separately by the module-level
//! `instance_soundness_diagnostics` query and does not affect the answers the
//! engine returns.

use hir::{
    Db as HirDb,
    anchor::DefId,
    ast::{
        Ident,
        function::{FuncParam, FuncSig},
        item::{AdtDef, ClassDef, ContractItem, FunctionDef, InstanceDef, Item, Module},
    },
    diag::LabelSpan,
    nameres as hir_nameres,
    span::{Spanned, SpannedElem},
};
use nameres::ModuleId;
use parser::{parse_diagnostics, parse_file_to_hir};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    BinderEnv, BuiltinClassId, ClassId, Db, Pred, PredKind, Ty, TyCtor, TyKind, TyScheme,
    TypeLowering, TypeckDiagnostic,
    alias::{AliasError, AliasNormalizer, normalize_pred_aliases},
    class_method_type_vars,
};

const DEFAULT_SOLVER_FUEL: usize = 16_384;

mod canonical;
mod coherence;
mod derived_abi;
mod derived_class;
mod derived_generic;
mod derived_storage;
mod display;
mod engine;
mod env;
mod evidence;
mod instance_facts;
mod r#match;
mod module_lookup;
mod soundness;

use canonical::{
    GoalRenaming, RigidVar, TableKey, actualize_answer, canonicalize_goal, canonicalize_local_given,
};
pub(crate) use coherence::{
    default_skipped_for_type_parameter, instance_head_source, without_comptime,
};
pub(crate) use derived_abi::{
    AbiEvidenceRole, MissingAbiDerivation, definition_abi_derivation,
    derived_abi_delegated_evidence, ty_mentions_adt as derived_abi_rep_mentions_adt,
};
use derived_abi::{
    DerivedAbiClauseSource, push_derived_abi_clauses, resolved_abi_clause_source,
    visible_abi_clause_source,
};
pub use derived_abi::{derived_abi_frames_tuple, derived_abi_tuple_ty};
pub(crate) use derived_class::class_derivation_diagnostics;
pub use derived_class::derived_class_plans;
use derived_class::derived_class_plans_with_resolutions;
use derived_class::derived_class_target_span;
pub(crate) use derived_generic::MethodFieldsShape;
pub use derived_generic::{
    derived_generic_instance_plan, derived_generic_plan, generic_class_for_module,
    generic_derivation_diagnostics,
};
use derived_generic::{
    derived_generic_instance_plan_with_resolutions, derived_generic_plan_with_resolutions,
    imported_generic_class, local_adt_infos, local_generic_class, visible_generic_class,
};
pub use derived_storage::is_store_writer;
use derived_storage::{
    DerivedStorageClauseSource, push_derived_storage_clauses, resolved_storage_clause_source,
    visible_storage_clause_source,
};
pub(crate) use derived_storage::{contract_field_storage_predicate, storage_access_note};
use display::{display_scheme_source, display_vars};
use engine::{Answer, TabledEngine};
#[cfg(test)]
pub(crate) use engine::{MAX_TABLE_ANSWERS, MAX_TERM_SIZE};
pub(crate) use env::closed_clause_main_types;
pub use env::{
    declared_superclass_predicates, direct_superclass_predicates, trait_env_for_module,
    trait_env_from_module_resolution, trait_env_from_module_resolution_and_imports,
    trait_env_with_givens,
};
use evidence::{apply_evidence, clause_evidence, solution_from_answers};
use instance_facts::{InstanceFact, module_instance_facts};
use r#match::{
    InstantiatedClause, MatchSubst, instantiate_clause, match_head, max_pred_var, offset_pred_vars,
    ty_equal, unify_ty,
};
pub(crate) use r#match::{clause_conditions_for_goal, collect_ty_vars, scheme_conditions_for_type};
use r#match::{collect_evidence_vars, collect_pred_vars, head_can_unify, strip_comptime_pred};
use module_lookup::{
    ident_text, module_for_def, scope_resolution_for_module_id, type_var_bindings, unique_modules,
    unique_preds, visible_class_modules,
};
pub use soundness::instance_soundness_diagnostics;

use crate::display::{display_class_source, display_pred_source, display_ty_source};

#[salsa::interned(debug)]
pub struct CanonicalGoal<'db> {
    /// Canonical class predicate.
    #[returns(clone)]
    pub pred: Pred<'db>,
    /// Goal variables that may be solved by instance matching.
    #[returns(ref)]
    pub allowed_vars: Vec<u32>,
}

/// Interned deterministic subset of trait solver clauses.
#[salsa::interned(debug)]
pub struct TraitClauseSetId<'db> {
    /// Clauses in their local resolution order.
    #[returns(ref)]
    pub clauses: Vec<ProgramClause<'db>>,
}

/// Stable sources that define a module-backed trait environment.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct ModuleTraitEnvSource<'db> {
    /// Modules whose visible class definitions contribute superclass clauses.
    pub superclass_modules: Vec<ModuleId<'db>>,
    /// Visible instance origins, in resolution order.
    pub instance_origins: Vec<nameres::Origin<'db>>,
    /// Local source for derived `Generic` clauses, when `Generic` is visible.
    pub derived_generic: Option<DerivedGenericClauseSource<'db>>,
    /// Consumer module whose instance-visible imported modules contribute
    /// definition-side compiler-derived instances.
    pub derived_generic_imports: ModuleId<'db>,
    /// Instance-visible modules whose ADTs contribute derived class clauses.
    pub derived_class_modules: Vec<ModuleId<'db>>,
}

/// Stable source of synthesized `Generic` clauses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DerivedGenericClauseSource<'db> {
    /// Module whose local ADTs may receive synthesized `Generic` clauses.
    pub module: ModuleId<'db>,
    /// Visible `Generic` class definition.
    pub generic: DefId<'db>,
    /// ABI marker and support definitions visible beside `Generic`.
    abi: Option<DerivedAbiClauseSource<'db>>,
    /// Storage marker and support definitions visible beside `Generic`.
    storage: Option<DerivedStorageClauseSource<'db>>,
}

/// Source layout for a base trait environment.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum BaseTraitEnvSource<'db> {
    /// File-backed module environment. Clause contents are queried from these
    /// stable sources so edits to one origin do not churn the whole env key.
    Module(ModuleTraitEnvSource<'db>),
    /// Ad-hoc environment built from an already resolved HIR module.
    Resolved {
        /// Clause subsets in final solver concatenation order.
        clause_sets: Vec<TraitClauseSetId<'db>>,
    },
    /// The clauses available while proving generated storage methods.
    StorageDerivation {
        /// The defining module's clauses with only proven access impls.
        clauses: TraitClauseSetId<'db>,
    },
}

/// Interned base trait environment for one module.
#[salsa::interned(debug)]
pub struct BaseTraitEnvId<'db> {
    /// Stable source description for visible builtin, superclass, instance,
    /// and synthesized clauses.
    #[returns(ref)]
    pub source: BaseTraitEnvSource<'db>,
}

/// Interned local assumptions layered on top of a base trait environment.
#[salsa::interned(debug)]
pub struct LocalGivensId<'db> {
    /// Local assumptions available while checking a polymorphic body.
    #[returns(ref)]
    pub preds: Vec<Pred<'db>>,
}

/// Interned trait environment for one solving context.
#[salsa::interned(debug)]
pub struct TraitEnvId<'db> {
    /// Module-level instance, superclass, and builtin clauses.
    #[returns(clone)]
    pub base: BaseTraitEnvId<'db>,
    /// Local assumptions available while checking a polymorphic body.
    #[returns(clone)]
    pub givens: LocalGivensId<'db>,
}

/// One type-class program clause: `head :- conditions`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct ProgramClause<'db> {
    /// Number of de Bruijn binders in scope for this clause.
    pub binder_count: u32,
    /// Clause head.
    pub head: Pred<'db>,
    /// Clause body predicates.
    pub conditions: Vec<Pred<'db>>,
    /// Evidence constructor produced by this clause.
    pub origin: ClauseOrigin<'db>,
}

/// Source of a program clause.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum ClauseOrigin<'db> {
    /// User-defined instance declaration.
    Instance { def: DefId<'db>, kind: InstanceKind },
    /// Compiler-defined fact.
    Builtin,
    /// Compiler-synthesized instance-like clause.
    Derived(DerivedClauseKind<'db>),
    /// Local given predicate from a checked body.
    Given,
    /// Superclass projection clause.
    Superclass(DefId<'db>),
}

/// Instance selection policy, classified once when a clause is constructed.
/// Standard defaults are library fallbacks; application and dependency
/// defaults share a higher tier without privileging any particular trait.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum InstanceKind {
    Regular,
    Default,
    StandardDefault,
}

impl<'db> ClauseOrigin<'db> {
    fn instance(db: &'db dyn Db, def: DefId<'db>, default: bool) -> Self {
        let kind = if !default {
            InstanceKind::Regular
        } else if crate::support::is_std_definition(db, def) {
            InstanceKind::StandardDefault
        } else {
            InstanceKind::Default
        };
        Self::Instance { def, kind }
    }

    pub(crate) fn is_default(&self) -> bool {
        matches!(
            self,
            Self::Instance {
                kind: InstanceKind::Default | InstanceKind::StandardDefault,
                ..
            }
        )
    }
}

/// Family of compiler-synthesized clauses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum DerivedClauseKind<'db> {
    /// Automatically derived `Generic` instance.
    Generic {
        /// ADT whose `Generic` instance was synthesized.
        adt: DefId<'db>,
    },
    /// Method spelling delegated to the signature shape of the declared fields.
    MethodFields {
        /// Nominal type whose declaration supplies the field lists.
        adt: DefId<'db>,
    },
    /// Concrete `T:ABIAttribs` instance backed by `T`'s Generic representation.
    AbiAttribs {
        /// ADT whose ABI metadata instance was synthesized.
        adt: DefId<'db>,
    },
    /// Variant-aware encoder for a multi-constructor ADT.
    AbiEncode {
        /// ADT whose encoder instance was synthesized.
        adt: DefId<'db>,
    },
    /// Concrete `ABIDecoder(T, reader):ABIDecode(T)` instance.
    AbiDecode {
        /// ADT whose decoder instance was synthesized.
        adt: DefId<'db>,
        /// `WordReader` class used by the synthesized instance context.
        word_reader: DefId<'db>,
    },
    /// Concrete `T:StorageSize` instance backed by `T`'s Generic representation.
    StorageSize {
        /// ADT whose storage-size instance was synthesized.
        adt: DefId<'db>,
    },
    /// Concrete `storage<T>: CanStore<T>` impl.
    CanStore {
        /// ADT whose storage instance was synthesized.
        adt: DefId<'db>,
        /// `StorageSize` class used by the synthesized instance context.
        storage_size: DefId<'db>,
    },
    /// Concrete `storage<T>: CanWrite<T>` impl backed by the Generic representation.
    CanWrite {
        /// ADT whose write instance was synthesized.
        adt: DefId<'db>,
        /// Size evidence used to locate the representation's fields.
        storage_size: DefId<'db>,
    },
    /// Class instance requested by an ADT `derive` attribute.
    Class {
        /// ADT whose class instance was synthesized.
        adt: DefId<'db>,
        /// Derived class definition.
        class: DefId<'db>,
        /// Target index in the source attribute, preserving duplicates.
        target_index: u32,
    },
    /// Lambda closure `invokable` instance.
    Closure,
}

/// Solver-facing plan for one class requested by an ADT `derive` attribute.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DerivedClassPlan<'db> {
    /// ADT whose instance is synthesized.
    pub adt: DefId<'db>,
    /// Derived class definition.
    pub class: DefId<'db>,
    /// Target index in source order.
    pub target_index: u32,
    /// Number of type binders in the synthesized clause.
    pub binder_count: u32,
    /// Synthesized instance head.
    pub head: Pred<'db>,
    /// Class constraints placed on every ADT type parameter.
    pub conditions: Vec<Pred<'db>>,
    /// Whether the ADT has no constructors and will use `absurd` methods.
    pub empty: bool,
}

/// Queryable plan for an automatically derived `Generic` instance.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DerivedGenericPlan<'db> {
    /// ADT whose instance is synthesized.
    pub adt: DefId<'db>,
    /// The binder of each of the ADT's own type parameters, in declaration
    /// order. An ADT declared in a generic contract has the contract's type
    /// parameters as binders before its own.
    pub params: Vec<u32>,
    /// SOP representation type used by `Generic(rep)`.
    pub rep: Ty<'db>,
    /// Match arms for the synthesized `Generic.from` method.
    pub from_arms: Vec<DerivedGenericFromArm<'db>>,
    /// Match arms for the synthesized `Generic.to` method.
    pub to_arms: Vec<DerivedGenericToArm<'db>>,
}

/// One constructor arm in a synthesized `Generic.from` body.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DerivedGenericFromArm<'db> {
    /// Constructor ordinal in source declaration order.
    pub ctor_index: u32,
    /// Number of fields in the source constructor parameter list.
    pub field_count: u32,
    /// Constructor name.
    pub ctor_name: String,
    /// Product payload representation before sum wrapping.
    pub product_rep: Ty<'db>,
    /// Number of `inr` wrappers before this case.
    pub inr_depth: u32,
    /// Whether this non-final case is wrapped in `inl`.
    pub wraps_inl: bool,
}

/// One representation arm in a synthesized `Generic.to` body.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct DerivedGenericToArm<'db> {
    /// Constructor ordinal in source declaration order.
    pub ctor_index: u32,
    /// Number of fields in the source constructor parameter list.
    pub field_count: u32,
    /// Constructor name.
    pub ctor_name: String,
    /// Product payload representation after sum unwrapping.
    pub product_rep: Ty<'db>,
    /// Number of `inr` pattern wrappers before this case.
    pub inr_depth: u32,
    /// Whether this non-final case is matched through `inl`.
    pub wraps_inl: bool,
}

/// Lifetime-free evidence tree for a solved obligation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum Evidence<'db> {
    /// Evidence built by selecting an instance and recursively solving its
    /// context predicates.
    Instance {
        /// Selected instance definition.
        instance: DefId<'db>,
        /// Clause type arguments after matching the goal.
        args: Vec<Ty<'db>>,
        /// Evidence for instance context predicates.
        sub_evidence: Vec<Evidence<'db>>,
    },
    /// Builtin or assumed evidence with no instance body.
    Builtin {
        /// Predicate discharged directly.
        pred: Pred<'db>,
    },
    /// Evidence obtained by projecting a superclass dictionary from evidence
    /// for the subclass.
    Superclass {
        /// Class declaration that introduced the superclass relationship.
        class: DefId<'db>,
        /// Predicate discharged by the projection.
        pred: Pred<'db>,
        /// Evidence for the subclass predicate.
        child: Box<Evidence<'db>>,
    },
    /// Evidence from a compiler-synthesized clause.
    Derived {
        /// Derived clause family.
        kind: DerivedClauseKind<'db>,
        /// Predicate discharged directly.
        pred: Pred<'db>,
        /// Evidence for synthesized clause context predicates.
        sub_evidence: Vec<Evidence<'db>>,
    },
}

/// Substitution snapshot attached to a solution candidate.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, salsa::SalsaValue)]
pub struct Substitution<'db> {
    /// Clause variable assignments in binder-index order.
    pub values: Vec<(u32, Ty<'db>)>,
}

/// One possible proof candidate.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct Candidate<'db> {
    /// Candidate substitution.
    pub subst: Substitution<'db>,
    /// Candidate evidence.
    pub evidence: Evidence<'db>,
}

/// Solver answer.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum Solution<'db> {
    /// Exactly one proof exists.
    Unique {
        /// Canonical substitution.
        subst: Substitution<'db>,
        /// Evidence tree.
        evidence: Evidence<'db>,
    },
    /// More than one non-overlapping proof candidate exists.
    Ambiguous {
        /// Competing candidates.
        candidates: Vec<Candidate<'db>>,
    },
    /// No proof exists.
    NoSolution,
}

/// Internal solver report used to surface fuel exhaustion.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct SolverReport<'db> {
    /// Solver answer.
    pub solution: Solution<'db>,
    /// Whether the solver exhausted its fuel before proving the goal.
    pub exhausted: bool,
    /// Fuel remaining after the top-level solve finished.
    pub fuel_remaining: usize,
    /// Tabled-engine counters, exposed for solver regression tests.
    pub stats: SolverStats,
    /// Why the proof the solver found was rejected: it relies on a default
    /// impl that another default impl may take precedence over, or tie with,
    /// once the type parameters are instantiated. The solution is then
    /// [`Solution::NoSolution`].
    pub undecided_default: Option<UndecidedDefault<'db>>,
}

/// A default impl that generic code cannot rule out.
///
/// A proof decided `goal`, a goal that mentions type parameters of the
/// checked body, with a default impl. `competitor` takes precedence over that
/// default or has its priority, does not apply to `goal` here, and may apply
/// once the type parameters are instantiated, so the instantiated goal could
/// resolve to a different impl than the generic code chose.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct UndecidedDefault<'db> {
    /// The goal the proof decided with a default impl, in the solved goal's
    /// variables.
    pub goal: Pred<'db>,
    /// The default impl that may apply once the type parameters are known.
    pub competitor: DefId<'db>,
    /// The competitor's conditions for `goal` that mention a type parameter
    /// and are not local assumptions.
    pub conditions: Vec<Pred<'db>>,
    /// Whether the competitor has the selected default's priority, so the
    /// goal would be ambiguous where both apply.
    pub ties: bool,
}

/// Internal tabled-engine counters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, salsa::SalsaValue)]
pub struct SolverStats {
    /// Number of table entries allocated during this solve.
    pub table_size: usize,
    /// Number of generator clause attempts.
    pub generator_steps: usize,
    /// Number of fresh answers admitted to tables.
    pub answers_found: usize,
}

/// Returns whether selected evidence introduces no variables beyond the goal
/// and its local assumptions. A unique but open answer is still ambiguous.
pub fn solver_answer_is_closed_over_goal<'db>(
    db: &'db dyn Db,
    goal: Pred<'db>,
    trait_env: TraitEnvId<'db>,
    subst: &Substitution<'db>,
    evidence: &Evidence<'db>,
) -> bool {
    let mut goal_vars = FxHashSet::default();
    collect_pred_vars(db, goal, &mut goal_vars);
    for given in trait_env.local_givens(db) {
        collect_pred_vars(db, *given, &mut goal_vars);
    }

    let mut answer_vars = FxHashSet::default();
    for (_, ty) in &subst.values {
        collect_ty_vars(db, *ty, &mut answer_vars);
    }
    collect_evidence_vars(db, evidence, &mut answer_vars);

    answer_vars.is_subset(&goal_vars)
}

/// Wraps a predicate as a solver goal.
pub fn canonical_goal<'db>(db: &'db dyn Db, pred: Pred<'db>) -> CanonicalGoal<'db> {
    CanonicalGoal::new(db, pred, Vec::new())
}

/// Wraps a predicate as a solver goal with bindable goal variables.
pub fn canonical_goal_with_allowed<'db>(
    db: &'db dyn Db,
    pred: Pred<'db>,
    mut allowed_vars: Vec<u32>,
) -> CanonicalGoal<'db> {
    allowed_vars.sort_unstable();
    allowed_vars.dedup();
    CanonicalGoal::new(db, pred, allowed_vars)
}

#[salsa::tracked(returns(clone))]
pub fn solve<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    goal: CanonicalGoal<'db>,
) -> Solution<'db> {
    solve_report(db, env, goal).solution
}

/// Tracked solver query that includes fuel exhaustion details.
#[salsa::tracked(returns(clone))]
pub fn solve_report<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    goal: CanonicalGoal<'db>,
) -> SolverReport<'db> {
    solve_goal(db, env, goal.pred(db), goal.allowed_vars(db))
}

fn solve_goal<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    goal: Pred<'db>,
    allowed_vars: &[u32],
) -> SolverReport<'db> {
    let mut solver = Solver::new(db, env, DEFAULT_SOLVER_FUEL);
    let allowed_vars = allowed_vars.iter().copied().collect();
    let mut report = solver.solve_pred_with_allowed(goal, &allowed_vars);
    report.fuel_remaining = solver.fuel;
    report.stats = solver.stats;
    report
}

#[cfg(test)]
pub(crate) fn solve_report_with_fuel<'db>(
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    goal: CanonicalGoal<'db>,
    fuel: usize,
) -> SolverReport<'db> {
    Solver::new(db, env, fuel).solve_pred_with_allowed(
        goal.pred(db),
        &goal.allowed_vars(db).iter().copied().collect(),
    )
}

impl<'db> SolverReport<'db> {
    fn new(solution: Solution<'db>, exhausted: bool) -> Self {
        Self {
            solution,
            exhausted,
            fuel_remaining: 0,
            stats: SolverStats::default(),
            undecided_default: None,
        }
    }
}

impl<'db> TraitEnvId<'db> {
    /// Returns the base program clauses visible to this environment.
    pub fn clauses(self, db: &'db dyn Db) -> Vec<ProgramClause<'db>> {
        self.clauses_ref(db).clone()
    }

    fn clauses_ref(self, db: &'db dyn Db) -> &'db Vec<ProgramClause<'db>> {
        env::base_trait_env_clauses(db, self.base(db))
    }

    /// Returns the base clauses relevant to the goal's class family.
    fn clauses_for_pred(self, db: &'db dyn Db, pred: Pred<'db>) -> &'db Vec<ProgramClause<'db>> {
        match pred.kind(db) {
            PredKind::InClass { class, .. } => {
                env::base_trait_env_class_clauses(db, self.base(db), *class)
            }
            PredKind::Eq { .. } | PredKind::Error => self.clauses_ref(db),
        }
    }

    /// Returns local given predicates layered over the base environment.
    pub fn local_givens(self, db: &'db dyn Db) -> &'db Vec<Pred<'db>> {
        self.givens(db).preds(db)
    }
}

struct Solver<'db> {
    db: &'db dyn Db,
    env: TraitEnvId<'db>,
    fuel: usize,
    stats: SolverStats,
}

impl<'db> Solver<'db> {
    fn new(db: &'db dyn Db, env: TraitEnvId<'db>, fuel: usize) -> Self {
        Self {
            db,
            env,
            fuel,
            stats: SolverStats::default(),
        }
    }

    /// Solve `goal`, selecting defaults independently for each tabled subgoal.
    /// The engine admits a default only when no non-default clause head can
    /// unify with that particular subgoal, so defaults do not mask specific
    /// instances but can still discharge conditions of a non-default parent.
    /// A selected proof is then rejected if a default it uses for a goal on
    /// type parameters may be overtaken once they are instantiated.
    fn solve_pred_with_allowed(
        &mut self,
        goal: Pred<'db>,
        allowed_goal_vars: &FxHashSet<u32>,
    ) -> SolverReport<'db> {
        let mut engine = TabledEngine::new(self.db, self.env, self.fuel);
        let result = engine.run(goal, allowed_goal_vars);
        self.fuel = result.fuel_remaining;
        self.stats.add(result.stats);

        // Variables of the checked body that the solver never instantiates:
        // goal variables it may not bind, and those of local assumptions.
        let mut type_params = FxHashSet::default();
        collect_pred_vars(self.db, goal, &mut type_params);
        type_params.retain(|var| !allowed_goal_vars.contains(var));
        for given in self.env.local_givens(self.db) {
            collect_pred_vars(self.db, *given, &mut type_params);
        }
        let answers =
            (!type_params.is_empty() && !result.exhausted).then(|| result.answers.clone());
        let mut report = SolverReport::new(
            solution_from_answers(self.db, self.env, result.answers),
            result.exhausted,
        );
        let undecided_default = match (answers, &report.solution) {
            (Some(answers), Solution::Unique { evidence, .. }) => {
                coherence::undecided_default(self.db, self.env, &answers, evidence, &type_params)
            }
            _ => None,
        };
        if undecided_default.is_some() {
            report.solution = Solution::NoSolution;
        }
        report.undecided_default = undecided_default;
        report.fuel_remaining = self.fuel;
        report.stats = self.stats;
        report
    }
}

impl SolverStats {
    fn add(&mut self, other: Self) {
        self.table_size += other.table_size;
        self.generator_steps += other.generator_steps;
        self.answers_found += other.answers_found;
    }
}
