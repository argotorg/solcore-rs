import Solcore.Prove.Determinism.FaultAdmission

namespace Solcore.Prove.Determinism.FaultStatements
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable {p : Program} {c : SourceSemantics.Context} {d : EvidenceEnvironment} {s : TypedSource} {env : Environment}
local instance : FormAdmission := .withFaults
local notation "Bad" => StatementFaults p c d s env
local notation "Block" => StatementsFault p c d s env
local notation "Expr" h:arg e:arg v:arg k:arg => Compared (ExpressionEvaluates p c d s env h e) (ExpressionFaults p c d s env h e) v k

structure Site (s : TypedSource) (i : StatementId) (shape : StatementForm) : Prop where
  present : ¬ StatementMissing s i
  form : StatementCases.AtForm s i shape

theorem site (src : sourceOK s) (mem : ContainsStatement s i n) (eq : n.form = f) : Site s i f :=
  ⟨fun missing => StatementAbsentIn.excludes_contains missing mem, StatementCases.atForm (sourceOK_success src) mem eq⟩

local macro "atSite " bad:ident " using " loc:ident : tactic =>
  `(tactic| (cases $bad:ident <;> expose_names <;> first
    | exact Site.present $loc:ident (by assumption)
    | cases (Site.form $loc:ident (by assumption)).symm.trans (by assumption)))

theorem uninitialized (at' : Site s i (.letDecl b none)) (mono : b.scheme.quantified = []) : NoFault (Bad h i) := by
  intro _ _ bad; atSite bad using at'; exact polymorphic mono

theorem initialized (at' : Site s i (.letDecl b (some e))) (mono : b.scheme.quantified = [])
    (child : NoFault (ExpressionFaults p c d s env h e)) : NoFault (Bad h i) := by
  intro _ _ bad; atSite bad using at'
  case polymorphicLet => exact polymorphic mono
  case letInitializer => exact child fault

theorem generalized (at' : Site s i (.letDecl b (some e))) (poly : b.scheme.quantified ≠ [])
    (cap : GeneralizedClosureCaptures c s captured b e closure) : NoFault (Bad h i) := by
  intro _ _ bad; atSite bad using at'
  case polymorphicLet => exact unsupported.not_captures cap
  case letInitializer => exact poly monomorphic

theorem returnUnit (at' : Site s i (.returnStmt none)) : NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'
theorem breakStmt (at' : Site s i .breakStmt) : NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'
theorem continueStmt (at' : Site s i .continueStmt) : NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'

theorem assembly (at' : Site s i (.assembly locals block)) (run : AssemblyExecutes env h locals block k) :
    NoFault (Bad h i) := by
  intro _ _ bad
  atSite bad using at'
  exact run.not_halts halts

theorem returnValue (at' : Site s i (.returnStmt (some e))) (child : NoFault (ExpressionFaults p c d s env h e)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

theorem expression (at' : Site s i (.expression e semi)) (child : NoFault (ExpressionFaults p c d s env h e)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

theorem assign (at' : Site s i (.assignValue a op rhs)) (child : NoFault (SourcePlaceAssignmentFaults p c d s env h a.target op rhs)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

theorem bitNot (at' : Site s i (.assignBitNot a)) (child : NoFault (SourcePlaceBitNotFaults p c d s env h a.target)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

theorem block (at' : Site s i (.block ids)) (child : NoFaultFrom (Block h ids)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

theorem branch (flag : Bool) (at' : Site s i (.ifThen e yes no)) (test : Expr h e (.bool flag) mid)
    (child : ∀ ids, (if flag then some yes else no) = some ids → NoFaultFrom (Block mid ids)) : NoFault (Bad h i) := by
  intro _ _ bad; atSite bad using at'
  case ifCondition => exact test.safe fault
  case ifConditionType => cases (test.agrees evaluate).1; exact not_boolean trivial
  all_goals obtain ⟨eq, rfl⟩ := test.agrees evaluate; cases eq; exact child _ rfl fault

local macro "matchFault " bad:ident " using " loc:ident scr:ident sel:ident : tactic =>
  `(tactic| (atSite $bad:ident using $loc:ident
             case matchScrutinee => exact Compared.safe $scr:ident (by assumption)
             all_goals obtain ⟨eqv, eqh⟩ := Compared.agrees $scr:ident $(Lean.mkIdent `scrutinee_evaluates); cases eqv; cases eqh
             case matchPattern => exact MatchCasesSelect.excludes_patternFault $sel:ident (by assumption)
             all_goals cases MatchCasesSelect.functional $sel:ident $(Lean.mkIdent `select)))

theorem matchArm (src : sourceOK s) (at' : Site s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Expr h res.scrutinee v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.arm ids bs))
    (ext : BindersExtend s.owner c (bs.map Prod.fst) inner)
    (alloc : BindersAllocate env hh (bs.map Prod.fst) (bs.map Prod.snd) boundEnv bound)
    (child : NoFaultFrom (StatementsFault p inner d s boundEnv bound ids)) : NoFault (Bad h i) := by
  intro _ _ bad; matchFault bad using at' scr sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  subst_vars
  cases Dynamic.BindersExtend.functional ext binders_extend
  obtain ⟨rfl, rfl⟩ := alloc.functional allocate_bindings
  exact child fault

theorem matchDefault (src : sourceOK s) (at' : Site s i (.matchWith res)) (mem : ContainsExpression s res.scrutinee n)
    (scr : Expr h res.scrutinee v mid) (hidden : Heap.Allocates mid n.type (some v) loc hh)
    (sel : MatchCasesSelect c v res.cases res.defaultBody (.default ids))
    (child : NoFaultFrom (Block hh ids)) : NoFault (Bad h i) := by
  intro _ _ bad; matchFault bad using at' scr sel
  cases expression_eq src mem scrutinee_contains
  obtain ⟨_, rfl⟩ := hidden.functional allocate_hidden
  exact child fault

theorem matchNone (at' : Site s i (.matchWith res)) (scr : Expr h res.scrutinee v mid)
    (sel : MatchCasesSelect c v res.cases res.defaultBody .noBranch) : NoFault (Bad h i) := by
  intro _ _ bad; matchFault bad using at' scr sel

theorem forStmt (at' : Site s i (.forLoop init test post ids))
    (start : ComparedControl (ForItemsExecute p c d s env h init) (NoFaultFrom (ForItemsFault p c d s env h init)) inner next mid)
    (child : NoFault (ForLoopFaults p inner d s next mid test post ids)) : NoFault (Bad h i) := by
  intro _ _ bad; atSite bad using at'
  case forInitializer => exact start.safe fault
  case forIteration => obtain ⟨rfl, rfl, rfl⟩ := start.agrees initializer_executes; exact child fault

theorem whileStmt (at' : Site s i (.whileLoop e ids)) (child : NoFault (WhileFaults p c d s env h e ids)) :
    NoFault (Bad h i) := by intro _ _ bad; atSite bad using at'; exact child fault

end Solcore.Prove.Determinism.FaultStatements
