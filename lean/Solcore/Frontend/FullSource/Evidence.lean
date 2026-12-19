import Solcore.Frontend.ProgramSignatures

/-! Trait evidence at a full-source use. Implementation variables are private to
each candidate. Its head and ordered prerequisites share one substitution. -/
namespace Solcore.Frontend.FullSourceEvidence
open TypeSystem TypedTraitResolution

abbrev Reason := TraitResolution.InconclusiveReason TraitId Ty ImplId

/-- A receipt over the original rules, after solving all siblings. -/
inductive Valid (rules : List ImplRule) (givens : List Predicate) : Evidence → Prop where
  | given (mem : g ∈ givens) : Valid rules givens (.byAssumption g)
  | impl (mem : rule ∈ rules)
      (matched : HeadMatchCertificate rule g (children.map TraitResolution.Evidence.goal) sub)
      (premises : ∀ child ∈ children, Valid rules givens child) :
      Valid rules givens (.byImpl g rule.id children)

/-- Each module sees implementations from its transitive import and re-export closure.
Like the builtin rules, the native prelude's implementations (the builtin sum module's
callable dictionaries) are seen in every module. Rule order stays the order in the
defining program. -/
structure Scope where
  signatures : ProgramSignatures
  visible : Workspace.ModuleId → List ImplRule

def scope (env : ProgramEnvironment) (s : ProgramSignatures) : Scope :=
  { signatures := s, visible := fun owner =>
      let seen := env.instanceModules owner
      s.resolutionRules.filter fun rule => match rule.id with
        | .builtin _ => true
        | .declaration id => isBuiltinSumModule id.moduleId || seen.contains id.moduleId }

private structure SearchState where
  next : Nat
  subst : Substitution := []

private def fresh (rule : ImplRule) (s : SearchState) : RuleMatchSubstitution × SearchState := Id.run do
  let ps := ruleParameters rule
  let vs := ruleVariables rule
  let param := ps.zipIdx.map fun (p, i) => (p, Ty.variable ⟨s.next + i⟩)
  let vars := vs.zipIdx.map fun (v, i) => (v, Ty.variable ⟨s.next + ps.length + i⟩)
  return (⟨param, vars⟩, {s with next := s.next + ps.length + vs.length})

private def under (σ : Substitution) (sub : RuleMatchSubstitution) : RuleMatchSubstitution :=
  ⟨sub.parameters.map (fun (p,t) => (p, σ.apply t)), sub.variables.map (fun (v,t) => (v, σ.apply t))⟩

private def unify (first : Nat) (s : SearchState) (a b : Predicate) : Option SearchState := do
  let cs ← headConstraints? (applySubstitution s.subst a) (applySubstitution s.subst b)
  let u ← (Unification.unify cs).toOption
  guard (u.domain.all fun v => v.index ≥ first)
  return {s with subst := u.compose s.subst}

private inductive ProofTree where
  | given (goal : Predicate)
  | impl (rule : ImplRule) (sub : RuleMatchSubstitution) (children : List ProofTree)

private def ProofTree.goal : ProofTree → Predicate
  | .given g => g
  | .impl r sub _ => sub.applyPredicate r.head

private abbrev Candidate := ProofTree × SearchState
private abbrev Answers := Except Reason

/-- A closed predicate list contains its written row first. Added goals project
the designated superclass of an earlier dictionary, in closure order. -/
private def closeChildren (ts : List ProgramTraitSignature) (sub : RuleMatchSubstitution)
    (declared closed : List Predicate) (children : List ProofTree) : Option (List ProofTree) := do
  let mut rows := declared.zip children
  for extra in closed.drop declared.length do
    let e ← rows.findSome? fun (pred, tree) => do
      let supers := superclassPredicatesIn ts pred
      let i ← supers.idxOf? extra
      match tree with
      | .given _ => some (.given (sub.applyPredicate extra))
      | .impl _ _ ps => ps[ps.length - supers.length + i]?
    rows := rows ++ [(extra, e)]
  return rows.map Prod.snd

private def mapGoals (solve : SearchState → Predicate → Answers (List Candidate))
    (s : SearchState) : List Predicate → Answers (List (List ProofTree × SearchState))
  | [] => .ok [([],s)]
  | g :: rest => do
    let mut out := []
    for (e,s') in ← solve s g do
      for (es,s'') in ← mapGoals solve s' rest do
        out := (e :: es,s'') :: out
    return out.reverse

private def standardDefault (id : ImplId) : Bool :=
  match id with
  | .declaration d => d.moduleId.library == .standard
  | .builtin _ => false

private def rigidSubject : Ty → Bool
  | .parameter _ => true
  | .product a _ => rigidSubject a
  | _ => false

/-- Specialize a defining-module superclass proof. Given leaves denote the
original written conditions and their projections. Substitute the actual
dictionaries at those slots before entering the implementation method. -/
private def specializeHeader (actual : RuleMatchSubstitution) (σ : Substitution)
    (rows : List (Predicate × ProofTree)) : ProofTree → Option ProofTree
  | .given g => (rows.find? (fun row => row.1 == applySubstitution σ g)).map Prod.snd
  | .impl r sub children => do
    let sub := under σ sub
    let selected : RuleMatchSubstitution :=
      ⟨sub.parameters.map (fun (p,t) => (p, actual.applyType t)),
       sub.variables.map (fun (v,t) => (v, actual.applyType t))⟩
    return .impl r selected (← children.attach.mapM fun ⟨e, _⟩ => specializeHeader actual σ rows e)
termination_by t => sizeOf t

private def solve (table : Scope) (first : Nat) :
    Nat → List Predicate → List ImplRule → List ProofTree → SearchState → Predicate → Answers (List Candidate)
  | fuel, active, rules, givens, s, g => do
    let goal := applySubstitution s.subst g
    if let some e := givens.find? (fun e => applySubstitution s.subst e.goal == goal) then
      return [(e,s)]
    if active.contains goal then throw (.cycle goal)
    let fuel + 1 := fuel | throw (.depthLimit goal)
    let givenMatches := givens.filterMap fun e => (unify first s e.goal goal).map (e, ·)
    let candidates := rules.filter (·.head.trait == goal.trait)
    let ordinary := candidates.filter (!·.isDefault)
    let blocked := rigidSubject goal.subject || ordinary.any (headCanUnify · goal)
    let tier := if blocked then ordinary else candidates
    let mut results := givenMatches
    for r in tier do
      let (sub, freshState) := fresh r s
      let some matched := unify first freshState (sub.applyPredicate r.head) goal | continue
      let row := r.id.declaration?.bind table.signatures.implementation?
      let declared := row.map (·.declaredWherePredicates) |>.getD r.wherePredicates
      let supers := superclassPredicatesIn table.signatures.traits r.head
      let closed := r.wherePredicates.take (r.wherePredicates.length - supers.length)
      let nested := solve table first fuel (goal :: active)
      for (written, solved) in ← mapGoals (nested rules givens) matched (declared.map sub.applyPredicate) do
        let some children := closeChildren table.signatures.traits sub declared closed written | continue
        if supers.isEmpty then
          results := results ++ [(.impl r sub children, solved)]
        else
          let headerRules := (r.id.declaration?.map (fun id => table.visible id.moduleId)).getD rules
          -- Resolve the generic declaration here. A specialization in an importing
          -- module cannot replace the instance the defining module chose.
          let start := max solved.next (ruleNextVariable r)
          for (headers, hs) in ← mapGoals (nested headerRules (closed.map ProofTree.given))
              ⟨start, []⟩ supers do
            let some actualHeaders := headers.mapM (specializeHeader sub hs.subst (closed.zip children))
              | continue
            results := results ++ [(.impl r sub (children ++ actualHeaders), { solved with next := hs.next })]
    return results

private theorem listed {xs : List α} [DecidableEq α] {x : α}
    (h : (xs.any fun y => decide (y = x)) = true) : x ∈ xs := by
  obtain ⟨_, mem, eq⟩ := List.any_eq_true.mp h
  exact of_decide_eq_true eq ▸ mem

private def checkTree (first : Nat) (rules : List ImplRule) (givens : List Predicate)
    (σ : Substitution) : (t : ProofTree) → Option { e : Evidence // Valid rules givens e }
  | .given g => do
    let goal := applySubstitution σ g
    if h : givens.any (fun g => decide (g = goal)) then return ⟨.byAssumption goal, .given (listed h)⟩ else none
  | .impl rule sub trees => do
    let sub := under σ sub
    let goal := sub.applyPredicate rule.head
    let cs ← trees.attach.mapM fun ⟨child, _⟩ => checkTree first rules givens σ child
    let children := cs.map Subtype.val
    guard ((sub.parameters.map Prod.snd ++ sub.variables.map Prod.snd).all
      fun t => t.freeVariables.all (·.index < first))
    if mem : rules.any (fun r => decide (r = rule)) then
      if dom : sub.parameters.map Prod.fst = ruleParameters rule ∧
          sub.variables.domain = ruleVariables rule then
        if eq : rule.wherePredicates.map sub.applyPredicate = children.map TraitResolution.Evidence.goal then
          return ⟨.byImpl goal rule.id children, .impl (listed mem)
            (.intro (ruleParameters_nodup rule) (ruleVariables_nodup rule) dom.1 dom.2 rfl eq)
            (by intro c hc; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc; exact x.property)⟩
        else none
      else none
    else none
termination_by t => sizeOf t

private def priority (rules : List ImplRule) : Evidence → Nat
  | .byAssumption _ => 0
  | .byImpl _ id _ =>
    if (rules.find? (·.id == id)).any (·.isDefault) then
      if standardDefault id then 4 else 3
    else 1

/-- Equal-priority distinct roots are incomparable. With the same root, all
differing children must prefer the same side (the Rust compiler's dictionary
order). -/
private def preference (rules : List ImplRule) (a b : Evidence) : Option Ordering := Id.run do
  if a == b then return some .eq
  let order := compare (priority rules a) (priority rules b)
  if order != .eq then return some order
  match a,b with
  | .byImpl _ i xs, .byImpl _ j ys =>
    if i != j || xs.length != ys.length then return none
    let mut best := Ordering.eq
    for ⟨x, _hx⟩ in xs.attach, y in ys do
      let some o := preference rules x y | return none
      if best != .eq && o != .eq && best != o then return none
      if o != .eq then best := o
    return some best
  | _,_ => return none
termination_by sizeOf a

private def rulePriority (rule : ImplRule) : Nat :=
  if rule.isDefault then (if standardDefault rule.id then 4 else 3) else 1

/-- The default implementations a proof uses, each with the goal it decides there. -/
private def defaultsUsed (rules : List ImplRule) : Evidence → List (ImplId × Predicate)
  | .byAssumption _ => []
  | .byImpl goal id children =>
    (if (rules.find? (·.id == id)).any (·.isDefault) then [(id, goal)] else []) ++
      children.attach.flatMap fun ⟨child, _⟩ => defaultsUsed rules child
termination_by e => sizeOf e

/-- `goal` with its type parameters opened to variables past its own. -/
private def opened (goal : Predicate) : Predicate :=
  let next := predicateNextVariable goal
  applyParameterSubstitution
    ((predicateParameters goal).zipIdx.map fun (p, i) => (p, Ty.variable ⟨next + i⟩)) goal

/-- A rule's conditions where its head meets `goal` with the goal's type parameters opened, or
none when the two cannot meet. -/
private def conditionsAt (rule : ImplRule) (goal : Predicate) : Option (List Predicate) := do
  let goal := opened goal
  let rule := freshenRuleFor rule goal
  let constraints ← headConstraints? rule.head goal
  let u ← (Unification.unify constraints).toOption
  return rule.wherePredicates.map (applySubstitution u)

/-- Whether no instantiation of `condition`'s variables can make it hold, as the Rust compiler's
`condition_refuted` decides it: a ground condition by solving it without givens; otherwise only one
of a trait declared in the program whose subject has a type at its head, by no rule's head meeting
it. -/
private def refuted (table : Scope) (rules : List ImplRule) (depth : Nat)
    (condition : Predicate) : Bool :=
  let types := condition.subject :: condition.arguments
  if types.all (·.freeVariables.isEmpty) && (predicateParameters condition).isEmpty then
    let first := predicateNextVariable condition
    match solve table first depth [] rules [] ⟨first, []⟩ condition with
    | .ok [] => true
    | _ => false
  else
    let rec head : Ty → Ty
      | .application f _ => head f
      | t => t
    match condition.trait, head condition.subject with
    | _, .variable _ | _, .parameter _ | _, .error => false
    | .declaration _, _ => !rules.any (headCanUnify · condition)
    | _, _ => false

/-- The Rust compiler's undecided default (`undecided_default`, `SC0207`): the selected proof uses a
default implementation for a goal over the body's type parameters, and another default of the same
or a preferred tier could take it over once they are instantiated. Its head meets the goal, no proof
found uses it there, and none of its conditions is refuted. The goal, the default used, and the
competitor. -/
private def undecidedDefault (table : Scope) (rules : List ImplRule) (depth : Nat)
    (answers : List Evidence) (selected : Evidence) : Option (Predicate × ImplId × ImplId) :=
  let applied := answers.flatMap (defaultsUsed rules)
  (defaultsUsed rules selected).findSome? fun (chosen, goal) => do
    guard !(predicateParameters goal).isEmpty
    let used ← rules.find? (·.id == chosen)
    let competitor ← rules.find? fun c =>
      c.isDefault && c.head.trait == goal.trait && c.id != chosen &&
        rulePriority c ≤ rulePriority used && !applied.contains (c.id, goal) &&
        match conditionsAt c goal with
        | some conditions => !conditions.any (refuted table rules depth)
        | none => false
    return (goal, chosen, competitor.id)

/-- Keep an undecided default distinct from two actual answers at an impl head. -/
inductive Failure where
  | search (failure : Reason)
  | undecided (goal : Predicate) (chosen rival : ImplId)

/-- A unique evidence tree for the unmodified caller goal. No fresh
implementation variable may escape, even when it occurs only in a premise. -/
def resolveDetailed (table : Scope) (owner : Workspace.ModuleId) (depth : Nat) (givens : List Predicate)
    (goal : Predicate) : Except Failure (Option {e : Evidence //
      e.goal = goal ∧ Valid table.signatures.resolutionRules givens e}) := do
  let rules := table.signatures.resolutionRules
  let first := givens.foldl (fun n g => max n (predicateNextVariable g)) (predicateNextVariable goal)
  let proposals ← (solve table first depth [] (table.visible owner)
    (givens.map ProofTree.given) ⟨first, []⟩ goal).mapError Failure.search
  let mut results := []
  for (tree, s) in proposals do
    let some e := checkTree first rules givens s.subst tree | match tree with
      | .impl r _ _ => throw (.search (.incompleteCandidates goal r.id))
      | .given _ => continue
    if eq : e.val.goal = goal then
      unless results.any (fun x => x.val == e.val) do
        results := results ++ [(⟨e.val, eq, e.property⟩ : {e : Evidence //
          e.goal = goal ∧ Valid rules givens e})]
  let best := results.filter fun a => !(results.any fun b => preference rules b.val a.val == some .lt)
  match best with
  | [] => return none
  | [one] =>
    match undecidedDefault table (table.visible owner) depth (results.map (·.val)) one.val with
    | some (goal, used, competitor) => throw (.undecided goal used competitor)
    | none => return some one
  | a :: b :: _ =>
    match a.val, b.val with
    | .byImpl _ i _, .byImpl _ j _ => throw (.search (.ambiguous goal i j))
    | _,_ => return none

/-- Ordinary callers expose both kinds of uncertainty as inconclusive selection. -/
def resolve (table : Scope) (owner : Workspace.ModuleId) (depth : Nat) (givens : List Predicate)
    (goal : Predicate) : Except Reason (Option {e : Evidence //
      e.goal = goal ∧ Valid table.signatures.resolutionRules givens e}) :=
  (resolveDetailed table owner depth givens goal).mapError fun
    | .search r => r
    | .undecided g i j => .ambiguous g i j

/-- Erasing the extra failure detail preserves the exact successful proof tree. -/
theorem resolve_of_detailed (table : Scope) (owner : Workspace.ModuleId) (depth : Nat)
    (givens : List Predicate) (goal : Predicate)
    {answer : Option {e : Evidence // e.goal = goal ∧ Valid table.signatures.resolutionRules givens e}}
    (h : resolveDetailed table owner depth givens goal = .ok answer) :
    resolve table owner depth givens goal = .ok answer := by
  unfold resolve
  rw [h] <;> rfl

end Solcore.Frontend.FullSourceEvidence
