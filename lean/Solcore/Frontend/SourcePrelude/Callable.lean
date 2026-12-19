import Solcore.Frontend.SourcePrelude.Callable.Evidence

namespace Solcore.Frontend.SourcePrelude.Callable
open SourceInference TypeSystem

/-- Overload trials need to know whether a packed function goal can be instantiated.
The one-argument dictionary subsumes every such erased head. This trial context ends
before finalization: evidence is selected there using the occurrence's actual arity. -/
def candidateContext (context : Context) : Context := Id.run do
  let sigs := context.signatures
  let some t := sigs.traits.find? (fun t => isBuiltinSumModule t.id.moduleId && t.name == "invokable")
    | return context
  let id := dictionaryId t.id 1
  let rule : ProgramImplRule := ⟨.declaration id, head t.id id 1, [], false⟩
  let others := sigs.implRules.filter fun r => match r.id with
    | .declaration i => i.moduleId != t.id.moduleId || r.head.trait != .declaration t.id
    | _ => true
  return {context with signatures := {sigs with implRules := rule :: others}}

structure Selections where
  arities : List (RequirementId × Nat) := []
  arguments : List (RequirementId × Observations) := []

/-- Propagate the selected callable's domain and codomain before weak numeric
literals default. Method inference alone sees three independent trait parameters. -/
def constrain (context : Context) (state : State) : Except Error State := do
  let some trait := context.signatures.traits.find? (fun t => isBuiltinSumModule t.id.moduleId && t.name == "invokable")
    | return state
  let mut out := state
  for row in state.requirements do
    let goal := Detail.applyPredicate out row.predicate
    unless goal.trait == .declaration trait.id do continue
    let [arg, ret] := goal.arguments | continue
    let types := Id.run do
      let givens := context.assumptions.filterMap fun p =>
        let p := Detail.applyPredicate out p
        if p.trait == goal.trait && p.subject == goal.subject then some p.arguments else none
      if let [[a,r]] := givens then return some (a,r)
      unless givens.isEmpty do return none
      if let .function domain result := goal.subject then return some (domain,result)
      let impls := context.signatures.implementations.filter fun i =>
        i.parameters.isEmpty && i.head.trait == goal.trait && i.head.subject == goal.subject
      if let [i] := impls then
        if let [a,r] := i.head.arguments then return some (a,r)
      return none
    if let some (domain, result) := types then
      out ← Detail.unify (← Detail.unify out arg domain) ret result
  return out

/-- Keep the selected arity by ledger identity. The same packed predicate can occur
twice with different dictionaries, even in the same body. -/
def finish (context : Context) (f : ProgramFunctionSignature) (state : State)
    (roots : List NodeId) (lambdas : LambdaShapes := []) : Except Error (State × Selections) := do
  let source := state.toTypedSource roots
  let some trait := context.signatures.traits.find? (fun t => isBuiltinSumModule t.id.moduleId && t.name == "invokable")
    | return (state, {})
  let shape := valueShape (aliases context.environment context.imports) context.signatures f source
    lambdas
    (source.nodes.length + 1) []
  let isGoal := fun (q : RequirementId) =>
    (state.requirements.find? (·.id == q)).any (·.predicate.trait == .declaration trait.id)
  let mut out := state
  let mut pins := []
  let mut observations := []
  for node in source.nodes do
    let .expression e := node | continue
    let args := match e.form with
      | .call _ xs _ | .methodCall _ _ _ xs => xs
      | _ => []
    if !args.isEmpty && !e.requirements.isEmpty then
      let mut observed := []
      for arg in args do
        if let some child := source.lookupExpression? arg then
          let t := state.resolve child.type
          if containsFunction t then observed := observed ++ observe t (← shape arg)
      if !observed.isEmpty then
        observations := e.requirements.map (fun q => (q,observed)) ++ observations
    match e.form with
    | .call receiver args (.indirect site) =>
      let callee ← shape receiver
      discard <| application callee (← args.mapM shape)
      let some recv := source.lookupExpression? receiver | throw (.missingChild (.expression e.id) (.expression receiver))
      let row ← match e.requirements.find? isGoal with
        | some row => pure row
        | none => do
          let .function domain result := state.resolve recv.type | continue
          let (q, next) := out.addRequirementWithId ⟨.declaration trait.id, recv.type, [domain, result]⟩
          out := next.modifyExpressionNode e.id fun n => {n with requirements := q :: n.requirements}
          pure q
      if let .fn ps _ := callee then pins := (row, ps.length) :: pins
      let coercionRows := site.argumentCoercions.flatMap (·.requirements)
      let packed ← match args with
        | [arg] => do
          unless site.argumentCoercions.isEmpty do
            out := out.modifyExpressionNode arg fun n => {n with
              type := site.argumentTypeAfterCoercion, coercions := n.coercions ++ site.argumentCoercions
              requirements := n.requirements ++ coercionRows}
          pure arg
        | _ => do
          let (id, next) := out.allocateExpressionId
          out := next.recordNode (.expression {
            id, span := e.span, type := site.argumentTypeAfterCoercion
            form := .tuple args, coercions := site.argumentCoercions, requirements := coercionRows})
          pure id
      out := out.modifyExpressionNode e.id fun n => {n with
        form := .methodCall trait.id "invoke" [] [receiver, packed]
        requirements := n.requirements.filter (!coercionRows.contains ·)}
    | .methodCall t "invoke" _ (receiver :: _) =>
      if t == trait.id then
        if let some row := e.requirements.find? isGoal then
          if let .fn ps _ ← shape receiver then pins := (row, ps.length) :: pins
    | .call _ args (.declaration inst) =>
      let some sig := context.signatures.functions.find? (·.id == inst.declaration) | continue
      let coercions := e.coercions.flatMap (·.requirements)
      let signatureRows := e.requirements.filter (!coercions.contains ·)
      for ((formal, goal), row) in (sig.scheme.predicates.zip inst.predicates).zip signatureRows do
        unless formal.trait == .declaration trait.id do continue
        let some index := sig.parameters.findIdx? (·.type == formal.subject) | continue
        let some arg := args[index]? | continue
        let .fn ps _ ← shape arg | continue
        if (state.requirements.find? (·.id == row)).any
            (fun r => Detail.applyPredicate state r.predicate == Detail.applyPredicate state goal) then
          pins := (row, ps.length) :: pins
    | _ => pure ()
  return (out, ⟨pins, observations⟩)

/-- Solve an occurrence-specific callable goal with its ordinary generated dictionary.
The underlying type must still instantiate that dictionary's packed head. All unpinned
rows, including generic givens and user implementations, use the normal solver. -/
def solve (pins : Selections) (context : Context) (state : State)
    (rows : List Requirement) : Except Error (List SolvedRequirement) :=
  rows.mapM fun row => do
    let goal := Detail.applyPredicate state row.predicate
    let ordinary := Detail.solveRequirementEvidence context state row
    let evidence ← match pins.arities.lookup row.id, goal.trait, goal.subject with
      | some n, .declaration trait, .function .. =>
        if Detail.requirementAssumption? context state goal || state.localSchemeAssumptions.contains row.id then
          ordinary
        else
          pure (.implementation (← selectedDictionary goal trait n))
      | _, _, _ =>
        match pins.arguments.lookup row.id with
        | none => ordinary
        | some observed =>
          match ← Detail.solveRequirementEvidence (candidateContext context) state row with
          | .assumption p => pure (.assumption p)
          | .implementation tree => pure (.implementation (← selectTree context state observed (.unknown, []) tree))
    return ⟨row.id, goal, evidence⟩

end Solcore.Frontend.SourcePrelude.Callable
