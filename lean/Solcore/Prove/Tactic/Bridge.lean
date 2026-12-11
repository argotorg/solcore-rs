import Solcore.Prove.Load.Method
import Solcore.Prove.Tactic.Extension
import Solcore.Prove.Tactic.Scope
import Solcore.Prove.Tactic.Equations

namespace Solcore.Prove.Tactic

open Lean Meta Elab Command
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- A simp argument is a theorem applied to these named facts. Only the selected body's
arguments are passed to the simplifier. -/
abbrev Rules := Array (Array Name)

structure Prepared where
  body : Name
  rules : Rules
  function : Bool
  base : Name

initialize prepared : SimplePersistentEnvExtension Prepared (NameMap Prepared) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.body e
    addImportedFn := fun modules => modules.foldl (fun m entries =>
      entries.foldl (fun m e => m.insert e.body e) m) {} }

private def keep (e : Expr) : Bool :=
  match e with
  | .const (.str _ last) _ =>
    e.isConstOf ``Load.emptySpan || ["id", "signature", "definition", "program", "module"].contains last
  | _ => false

/-- One step of `small`: an expression it keeps, or its head in constructor form. -/
private def smallStep (e : Expr) : MetaM TransformStep := do
  if e.isLit || e.isFVar || keep e || (← isType e) || (← isProof e) then return .done e
  let v ← whnfHeadPred e (fun x => return !keep x)
  if v.isLit || v.isFVar || keep v then return .done v
  -- Quote assembly literals at the public word type, independently of the Fin
  -- modulus expression in the loader's quotation.
  if v.isAppOf ``Evm.Yul.Literal.word then
    let magnitude ← whnf (← mkAppM ``Fin.val #[v.appArg!])
    if let some n ← getNatValue? magnitude then
      return .done (mkApp (mkConst ``Evm.Yul.Literal.word)
        (mkApp (mkConst ``Core.Word.ofNatModulo) (mkNatLit n)))
  if v.isAppOf ``Nat.succ then
    if let some n ← getNatValue? v then return .done (mkNatLit n)
  return .continue (some v)

/-- Materialize small data in constructor form, stopping at the loader's named entries.
Kernel reduction of a discriminant can still inspect an identity to choose a branch. -/
private def small (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := smallStep) (skipConstInApp := true)

/-- The elements of a list, each as `small` gives it, with one cache for all of them. The spine
is walked in a loop: `small` of the whole list nests one level per element, and a body's nodes
and sites grow with the body. -/
private def smallElements (e : Expr) : MetaM (Array Expr) := do
  let mut cache := {}
  let mut xs := #[]
  let mut e := e
  repeat
    let v ← whnfHeadPred e (fun x => return !keep x)
    match_expr v with
    | List.cons _ x rest =>
      let (x, next) ← Meta.transformWithCache x cache (pre := smallStep) (skipConstInApp := true)
      xs := xs.push x
      cache := next
      e := rest
    | List.nil _ => return xs
    | _ => throwError "expected a list of loaded data, got {v}"
  return xs

/-- Constructor form of closed loader data, retaining the loader's named identities. -/
def loadedTerm (e : Expr) : MetaM Expr := small e

private def elements (e : Expr) : MetaM (Array Expr) := do
  let some xs ← getListLit? e | throwError "expected a list of loaded data, got {e}"
  return xs

private def valueOfSome (operation : Expr) : MetaM Expr := do
  let result ← whnf operation
  unless result.isAppOf ``Option.some do throwError "static check returned none:{indentExpr operation}"
  return result.appArg!

/-- Index literal facts by the decoded numeral. The spelling can contain several digit
operations, which are definitionally equal but have different simp discrimination keys. -/
private def literalValue (op : Expr) : MetaM Expr := do
  let value ← whnf (← valueOfSome op)
  if value.isAppOf ``Value.word then
    let magnitude ← whnf (← mkAppM ``Fin.val #[value.appArg!])
    if let some n ← getNatValue? magnitude then
      return mkApp (mkConst ``Value.word) (mkApp (mkConst ``Core.Word.ofNatModulo) (mkNatLit n))
  return ← small value

private structure Family where
  base : Expr
  tail : Expr
  program : Expr

private abbrev GenM := ReaderT Family MetaM

private def generalizeProgram (f : Family) (e p : Expr) : MetaM Expr := do
  let value := e.replace fun x => if x == f.program then some p else none
  if value.containsFVar f.tail.fvarId! then
    throwError "static calculation inspects the extension beyond the loaded prefix"
  return value

private def dataDef (name : Name) (value : Expr) (transparent := false) : GenM Expr := do
  let f ← read
  let varies := value.containsFVar f.tail.fvarId!
  let term ← if varies then withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      mkLambdaFVars #[p] (← generalizeProgram f value p)
    else pure value
  Load.addData name (← inferType term) term
  if transparent then setReducibleAttribute name
  return if varies then mkApp (mkConst name) f.program else mkConst name

private def fact (name : Name) (lhs rhs : Expr) (vars : Array Expr := #[])
    (witness : Option Expr := none) : GenM Name := do
  let f ← read
  let prop ← mkForallFVars vars (← mkEq lhs rhs)
  let proof ← mkLambdaFVars vars (← witness.elim (mkEqRefl rhs) pure)
  if prop.containsFVar f.tail.fvarId! then
    withLocalDeclD `p (mkConst ``SourceSemantics.Program) fun p => do
      let motive ← mkLambdaFVars #[p] (← generalizeProgram f prop p)
      let onTail ← mkLambdaFVars #[f.tail] proof
      let lifted := mkApp3 (mkConst ``overExtensions) f.base motive onTail
      -- Give the theorem its public type, independently of the proof term.
      withLocalDeclD `extension (mkApp2 (mkConst ``Program.Extends) f.base p) fun ext => do
        let type ← mkForallFVars #[p, ext] (← generalizeProgram f prop p)
        let pf ← mkLambdaFVars #[p, ext] (mkApp2 lifted p ext)
        Load.addFact name type pf
  else
    Load.addFact name prop proof
  return name

private def someFact (n : Name) (lhs rhs : Expr) : GenM Name := do
  fact n lhs (← mkSome (← inferType rhs) rhs)

private def boolFact (n : Name) (lhs : Expr) : GenM Name :=
  fact n lhs (mkConst ``Bool.true)

private def suffix (parent : Name) (label : String) (i : Nat) : Name :=
  parent.str (label ++ toString i)

private def field (name : Name) (x : Expr) := mkApp (mkConst name) x

private def indexOfId (id : Expr) : MetaM Nat := do
  let index := id.appArg!.appArg!
  let some i ← getNatValue? index | throwError "invalid occurrence index {index}"
  return i

private structure Build where
  name : Name
  program : Expr
  dict : Expr
  source : Expr
  context : Expr
  nodes : Array Expr
  rules : Rules := #[]
  contexts : Std.HashMap Expr Expr := {}

/-- Each generated context is shared by all the nodes in its scope. -/
private def bindOne (b : Build) (ctx binder : Expr) : GenM (Build × Expr × Name) := do
  let id := field ``TypedBinder.id binder
  let key ← small id
  let some index ← getNatValue? key.appArg! | throwError "invalid binder {binder}"
  let n := suffix b.name "bind" index
  if let some next := b.contexts[key]? then return (b, next, n)
  let next ← dataDef (suffix b.name "context" index)
    (← mkAppM ``SourceSemantics.Context.withLocal #[ctx, id, field ``TypedBinder.scheme binder,
      field ``TypedBinder.schemeRequirements binder])
  let op := mkApp3 (mkConst ``extendBinder?) (field ``TypedSource.owner b.source) ctx binder
  let f ← someFact n op next
  return ({ b with contexts := b.contexts.insert key next, rules := b.rules.push #[f] }, next, f)

private def atScope (b : Build) (binders : Array Expr) : GenM (Build × Expr) := do
  let mut state := b
  let mut ctx := b.context
  for binder in binders do
    let (next, extended, _) ← bindOne state ctx binder
    state := next
    ctx := extended
  return (state, ctx)

private def lookup (b : Build) (original subst old node : Expr) (i : Nat) : GenM Build := do
  let expr := node.isAppOf ``Node.expression
  let raw := node.appArg!
  let id := raw.getAppArgs[0]!
  let op := if expr then ``TypedSource.lookupExpression? else ``TypedSource.lookupStatement?
  let f := suffix b.name "lookup" i
  let lkp := if expr then ``Load.Numbered.lookupExpression? else ``Load.Numbered.lookupStatement?
  let lift := if expr then ``lookupExpression?_applyTypedSource else ``lookupStatement?_applyTypedSource
  let named := original.constName!.getPrefix
  let position ← mkSome (mkConst ``Node) old
  let base := mkAppN (mkConst lkp) #[mkConst (named ++ `requirements), original,
    mkConst (named ++ `numbered), mkNatLit i, old.appArg!, ← mkEqRefl position]
  let proof := mkAppN (mkConst lift) #[original, id, old.appArg!, base, subst]
  Load.addFact f (← mkEq (mkApp2 (mkConst op) b.source id) (← mkSome (← inferType raw) raw)) proof
  let run := if expr then ``evalExpression_of_lookup else ``evalStatement_of_lookup
  let rules := (b.rules.push #[f]).push #[run, f]
  return { b with rules := if expr then rules else rules.push #[``evalFunctionStatements_last, f] }

private def reflSome (value : Expr) : MetaM Expr := do
  mkEqRefl (← mkSome (← inferType value) value)

/-- Resolve the loaded position in the program that the user is preparing against. -/
private def indexedEntry? (goal id name : Expr) : GenM (Option (Expr × Expr)) := do
  let family ← read
  let libraries := Load.libraries.getState (← getEnv)
  let some base := libraries.find? (·.program == family.base.constName!) | return none
  let some impl := id.constName? | return none
  let some method := getStringValue? name | return none
  let definition := impl.getPrefix.str method ++ `definition
  let chain := base.under.push base.namespaceName
  let some idx := libraries.findSome? (fun lib =>
    if chain.contains lib.namespaceName then lib.methodIndex? libraries definition else none) | return none
  let index := toExpr idx
  let_expr TraitResolution.Predicate.mk _ _ trait _ _ := goal | return none
  let_expr ProgramTraitId.declaration traitId := trait | return none
  let some tr := traitId.constName? | return none
  -- Use the named rows as the candidate. The indexed certificate below checks all four.
  let entry := mkApp4 (mkConst ``MethodEntry.mk) (mkConst (impl.getPrefix ++ `signature))
    (mkConst (tr.getPrefix ++ `signature)) (mkConst (definition.getPrefix ++ `signature)) (mkConst definition)
  let ext := mkApp2 (mkConst ``Program.extends_extend) family.base family.tail
  let certificate := mkAppN (mkConst ``Load.MethodIndex.methodEntry?_of_extends)
    #[index, family.base, family.program, ext, mkConst (base.namespaceName ++ `distinct),
      goal, id, name, entry, ← reflSome entry]
  return some (entry, certificate)

/-- Specialize the substitution checked against the primary children, the dispatch rows,
and the callee dictionary projected by this definition's header recipe. -/
private def entrySelection (localCall : Expr) : MetaM (Expr × Expr) := do
  unless localCall.isAppOf ``selectEntry? do throwError "expected an evaluator method entry, got {localCall}"
  let application := mkAppN (mkConst ``selectEntry?_of_facts) localCall.getAppArgs
  let (args, _, conclusion) ← forallMetaTelescope (← inferType application)
  for arg in args do
    let type ← instantiateMVars (← inferType arg)
    if let some (_, lhs, rhs) := type.eq? then
      if rhs.hasExprMVar then
        let value ← small (← valueOfSome lhs)
        unless ← isDefEq rhs (← mkSome (← inferType value) value) do
          throwError "inconsistent method specialization at {lhs}"
      arg.mvarId!.assign (← mkEqRefl (← instantiateMVars rhs))
  return (← instantiateMVars conclusion, ← instantiateMVars (mkAppN application args))

/-- Read the candidate from the row and its dictionary. The generated reflexivity proof
checks the full evidence validation against the program prefix. -/
private def closedRow (b : Build) (ctx requirement : Expr) : GenM (Expr × Expr) := do
  let row ← small (← valueOfSome (mkApp2 (mkConst ``findRequirement?) ctx requirement))
  let evidence := field ``SolvedRequirement.evidence row
  let closed ← valueOfSome (mkApp2 (mkConst ``closeEvidence?) b.dict (mkApp (mkConst ``predicateTraitEvidence) evidence))
  return (row, ← small closed)

private def prepareMethod (b : Build) (i : Nat) (ctx name types owned : Expr) : GenM Name := do
  let_expr List.cons _ primary rest := owned | throwError "method call lacks a primary requirement"
  let (row, closed) ← closedRow b ctx primary
  let_expr TraitEvidence.implementation goal implementation premises := closed
    | throwError "method evidence does not select an implementation"
  let_expr ProgramImplId.declaration id := implementation | throwError "method of a builtin implementation"
  let (entry, indexed) ← match ← indexedEntry? goal id name with
    | some indexed => pure indexed
    | none => do
      -- An explicit base outside the loader's catalog can still contain this entry.
      let entry ← small (← valueOfSome (mkApp4 (mkConst ``methodEntry?) b.program goal id name))
      pure (entry, ← reflSome entry)
  let dispatch := mkAppN (mkConst ``selectMethod?_of_entry)
    #[b.program, ctx, b.dict, name, types, primary, rest, row, goal, id, premises, entry,
      ← reflSome row, ← reflSome closed, indexed]
  let dispatchEq ← inferType dispatch
  let some (_, lhs, localCall) := dispatchEq.eq? | throwError "invalid method selection equation"
  let (eq, proof) ← entrySelection localCall
  let some (_, _, rhs) := eq.eq? | throwError "invalid entry selection equation"
  let pair := rhs.appArg!
  let body := pair.getAppArgs[2]!
  let instanceBody ← dataDef (suffix b.name "method" i) (mkApp3 (mkConst ``methodBodyInstance)
    b.program entry (← small body.getAppArgs[2]!)) true
  let result ← mkAppM ``Prod.mk #[instanceBody, pair.getAppArgs[3]!]
  fact (suffix b.name "selectMethod" i) lhs (← mkSome (← inferType result) result)
    (witness := ← mkEqTrans dispatch proof)

private def declarationFacts (b : Build) (i : Nat) (ctx inst owned : Expr) : GenM (Name × Name) := do
  let valid ← boolFact (suffix b.name "valid" i) (mkApp2 (mkConst ``declarationInstantiationValid) ctx inst)
  let op := mkApp4 (mkConst ``produceEnvironment?) ctx b.dict owned (field ``DeclarationInstantiation.predicates inst)
  let entries ← (← elements owned).mapM fun requirement => do
    let (row, closed) ← closedRow b ctx requirement
    mkAppM ``Prod.mk #[← small (field ``SolvedRequirement.predicate row), closed]
  let entryType ← mkAppM ``Prod #[mkConst ``ProgramPredicate, mkConst ``TraitEvidence]
  let produced ← someFact (suffix b.name "produces" i) op (Load.listExpr entryType entries)
  return (valid, produced)

/-- The facts a lambda's closures need: the frame, the parameters' context, and for each
binder in scope whether the closure copies it. A closure's frame does not depend on what it
captured, so one fact covers every closure of the lambda. The signatures agree by `rfl`. -/
private def lambdaFacts (b : Build) (i : Nat) (ctx params : Expr) (locals : Array Expr) :
    GenM Build := do
  let n := suffix b.name
  let owner := field ``TypedSource.owner b.source
  let target := mkApp4 (mkConst ``closureFrameOK) b.program ctx b.dict owner
  let (hyps, _, conclusion) ← forallMetaTelescope (← inferType (mkConst ``closureFrameOK_of))
  unless ← isDefEq conclusion (← mkEq target (mkConst ``Bool.true)) do
    throwError "invalid closure frame at {ctx}"
  for hyp in hyps.extract 4 hyps.size do
    let type ← instantiateMVars (← inferType hyp)
    let some (_, lhs, rhs) := type.eq? | hyp.mvarId!.assign (← mkDecideProof type)
    hyp.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
  let frame ← fact (n "closureFrame" i) target (mkConst ``Bool.true)
    (witness := ← instantiateMVars (mkAppN (mkConst ``closureFrameOK_of) hyps))
  let mut b := b
  let mut extended := ctx
  for binder in ← elements params do
    let (next, context, _) ← bindOne b extended binder
    b := next
    extended := context
  let extend := mkApp3 (mkConst ``extendBinders?) owner ctx params
  let parameters ← someFact (n "closureParameters" i) extend extended
  let mut rules := b.rules.push #[``closureStep_of_facts, frame, parameters]
  let inputs ← elements (← small (field ``TypedSource.inputs b.source))
  for binder in inputs ++ locals do
    let id ← small (field ``TypedBinder.id binder)
    let some index ← getNatValue? id.appArg! | throwError "invalid binder {binder}"
    let name := suffix b.name "copied" index
    if (← getEnv).contains name then continue
    let op := mkApp2 (mkConst ``CaptureBinders.copiedBinder?) b.source id
    rules := rules.push #[← fact name op (← small (← whnf op))]
  return { b with rules }

private def expression (b : Build) (i : Nat) (ctx node : Expr) (locals : Array Expr) :
    GenM Build := do
  let form := node.getAppArgs[3]!
  let args := form.getAppArgs
  let n := suffix b.name
  let owned ← small (← valueOfSome (mkApp2 (mkConst ``ownedRequirements?)
    node.getAppArgs[4]! node.getAppArgs[5]!))
  let mut rules := b.rules
  match form.getAppFn.constName! with
  | ``ExpressionForm.reference =>
    if args[1]!.isAppOf ``ReferenceResolution.declaration then
      let (valid, produced) ← declarationFacts b i ctx args[1]!.appArg! owned
      rules := (rules.push #[valid]).push #[produced]
  | ``ExpressionForm.call =>
    let callee := args[0]!
    let resolution := args[2]!
    if resolution.isAppOf ``CallResolution.declaration then
      let resolved := resolution.appArg!
      let inst ← dataDef (n "instantiation" i) resolved true
      let j ← indexOfId callee
      let direct ← boolFact (n "direct" i) (mkApp2 (mkConst ``directCallee) b.nodes[j]!.appArg! inst)
      let (valid, produced) ← declarationFacts b i ctx inst owned
      let decl := resolved.getAppArgs[0]!
      if let some id := decl.constName? then
        let defn := id.getPrefix ++ `definition
        if (← getEnv).contains defn then
          let body ← dataDef (n "callee" i) (mkApp3 (mkConst ``functionBodyInstance)
            b.program (mkConst defn) inst) true
          let _ ← someFact (n "instance" i) (mkApp2 (mkConst ``functionInstance?) b.program inst) body
      rules := rules.push #[``evalForm_directApply, n "lookup" j, direct, valid, produced]
    else if resolution.isAppOf ``CallResolution.indirect then
      let metadata := resolution.appArg!
      let empty ← fact (n "noCoercions" i) (field ``IndirectCallResolution.argumentCoercions metadata)
        (Load.listExpr (mkConst ``CoercionStep) #[])
      let arity ← fact (n "arity" i) (← mkAppM ``List.length #[args[1]!])
        (field ``IndirectCallResolution.argumentCount metadata)
      rules := rules.push #[``evalForm_indirectCall, empty, arity]
  | ``ExpressionForm.methodCall =>
    let f ← prepareMethod b i ctx args[1]! args[2]! owned
    rules := rules.push #[``evalForm_methodCall, f]
  | ``ExpressionForm.lambda => return ← lambdaFacts b i ctx args[0]! locals
  | ``ExpressionForm.constructor =>
    rules := rules.push #[← boolFact (n "constructor" i)
      (mkApp2 (mkConst ``constructorInstantiationValid) ctx args[0]!)]
  | ``ExpressionForm.integerLiteral | ``ExpressionForm.fromIntegerLiteral =>
    let res := args[1]!
    let test := mkApp3 (mkConst ``requirementProves) ctx (field ``IntegerLiteralResolution.requirement res)
      (field ``ProgramSignatures.builtinIntPredicate (field ``IntegerLiteralResolution.targetType res))
    rules := rules.push #[← boolFact (n "literalEvidence" i) test]
    let op := mkApp2 (mkConst ``integerLiteralValue?) args[0]! res
    if (← whnf op).isAppOf ``Option.some then
      rules := rules.push #[← someFact (n "literal" i) op (← literalValue op)]
  | _ => pure ()
  return { b with rules }

/-- Read one representative value from a prefix pattern, putting a fresh value at each
binder and wildcard. A constructor with fields thus gives one law for all its payloads. -/
private def caseValue (code vars : Array Expr) : MetaM (Option Expr) := do
  let mut stack : List Expr := []
  for i in (List.range code.size).reverse do
    let instruction := code[i]!
    let args := instruction.getAppArgs
    match instruction.getAppFn.constName! with
    | ``MatchPatternInstruction.wildcard | ``MatchPatternInstruction.binder =>
      stack := vars[i]! :: stack
    | ``MatchPatternInstruction.boolLiteral =>
      stack := field ``Value.bool args[0]! :: stack
    | ``MatchPatternInstruction.integerLiteral =>
      let op := mkApp2 (mkConst ``integerLiteralValue?) args[0]! args[1]!
      stack := (← valueOfSome op) :: stack
    | ``MatchPatternInstruction.tuple | ``MatchPatternInstruction.constructor =>
      let some count ← getNatValue? args.back! | return none
      if stack.length < count then return none
      let vs := Load.listExpr (mkConst ``Value) (stack.take count).toArray
      let shape := if instruction.isAppOf ``MatchPatternInstruction.tuple then field ``packValues vs
        else mkApp2 (mkConst ``Value.constructed) args[0]! vs
      stack := (← small shape) :: stack.drop count
    | _ => return none
  return stack.head?

private def shapeFact (name : Name) (ctx cases fallback instructions : Expr) :
    GenM (Option Name) := do
  let code ← elements instructions
  withLocalDeclsD (code.mapIdx fun i _ => (Name.mkSimple s!"v{i}", fun _ => pure (mkConst ``Value)))
    fun vars => do
      let some value ← caseValue code vars | return none
      let op := mkApp4 (mkConst ``selectCase?) ctx value cases fallback
      let selected ← whnf op
      -- An earlier literal can still distinguish two values of this shape.
      unless selected.isAppOf ``Option.some do return none
      let rhs ← small selected
      let used := vars.filter fun v => value.containsFVar v.fvarId!
      return some (← fact name op rhs used)

private def prepareMatch (b : Build) (i : Nat) (ctx m : Expr) : GenM Build := do
  let scrutinee := m.getAppArgs[0]!
  let j ← indexOfId scrutinee
  let res ← dataDef (suffix b.name "match" i) m true
  let cases ← small (field ``MatchResolution.cases m)
  let fallback ← small (field ``MatchResolution.defaultBody m)
  let mut rules := b.rules.push #[``evalStatementForm_match, res.constName!, suffix b.name "lookup" j]
  let mut codes := #[]
  let mut b := b
  let mut shapes : Rules := #[]
  for arm in ← elements cases do
    let pattern := field ``TypedMatchCase.pattern arm
    let code ← small (← valueOfSome (mkApp2 (mkConst ``patternCode) ctx pattern))
    let armName := suffix res.constName! "arm" codes.size
    if let some shape ← shapeFact (armName ++ `select) ctx cases fallback code.getAppArgs[3]! then
      shapes := shapes.push #[shape]
    for (instruction, j) in (← elements code.getAppArgs[3]!).toList.zipIdx do
      if instruction.isAppOf ``MatchPatternInstruction.integerLiteral then
        let litName := suffix armName "literal" j
        let res := instruction.appArg!
        let op := mkApp3 (mkConst ``requirementProves) ctx (field ``IntegerLiteralResolution.requirement res)
          (field ``ProgramSignatures.builtinIntPredicate (field ``IntegerLiteralResolution.targetType res))
        rules := rules.push #[← boolFact (litName ++ `evidence) op]
        let value := mkApp2 (mkConst ``integerLiteralValue?) instruction.getAppArgs[0]! res
        rules := rules.push #[← someFact litName value (← literalValue value)]
    let binders ← small (field ``CaptureBinders.patternBinders pattern)
    let mut extended := ctx
    for binder in ← elements binders do
      let (next, context, _) ← bindOne b extended binder
      b := next
      extended := context
    let extend := mkApp3 (mkConst ``extendBinders?) (field ``TypedSource.owner b.source) ctx binders
    rules := rules.push #[← someFact (armName ++ `binders) extend extended]
    codes := codes.push (← mkAppM ``Prod.mk #[code, ← small (field ``TypedMatchCase.body arm)])
  let compiled := Load.listExpr (mkConst ``Arm) codes
  let rule ← withLocalDeclD `value (mkConst ``Value) fun v => do
    let lhs := mkApp4 (mkConst ``selectCase?) ctx v cases fallback
    let rhs := mkApp4 (mkConst ``selectArms) ctx v compiled fallback
    fact (suffix b.name "selectCase" i) lhs rhs #[v]
  return { b with rules := rules.push #[rule] ++ shapes }

private def prepareSite (b : Build) (site : Expr) : GenM Build := do
  let tag := site.getAppArgs[2]!
  let i ← indexOfId tag.appArg!
  let locals ← elements site.getAppArgs[3]!
  let (b, ctx) ← atScope b locals
  let node := b.nodes[i]!.appArg!
  if tag.isAppOf ``NodeId.expression then return ← expression b i ctx node locals
  let form := node.getAppArgs[3]!
  if form.isAppOf ``StatementForm.matchWith then return ← prepareMatch b i ctx form.appArg!
  if form.isAppOf ``StatementForm.letDecl then
    let (b, _, f) ← bindOne b ctx form.getAppArgs[0]!
    let eq := if form.appArg!.isAppOf ``Option.none then ``evalStatementForm_letUninitialized
      else ``evalStatementForm_letInitialized
    return { b with rules := b.rules.push #[eq, f] }
  if form.isAppOf ``StatementForm.forLoop then
    let mut b := b
    let mut inner := ctx
    for item in (← elements form.getAppArgs[0]!) ++ (← elements form.getAppArgs[2]!) do
      if item.isAppOf ``ForItemForm.letDecl then
        let (next, extended, f) ← bindOne b inner item.getAppArgs[0]!
        inner := extended
        let eq := if item.appArg!.isAppOf ``Option.none then ``evalForItem_letUninitialized
          else ``evalForItem_letInitialized
        b := { next with rules := next.rules.push #[eq, f] }
    return b
  return b

private def prepareBody (name : Name) (p body dict specialized : Expr) (isFunction : Bool) : GenM Prepared := do
  let srcOf := field ``BodyInstance.source body
  let src ← dataDef (name ++ `source) specialized
  let ctx := field ``BodyInstance.context body
  let inputs := field ``TypedSource.inputs src
  let inputData ← small inputs
  let rootOp := field ``statementRoots? (field ``TypedSource.roots srcOf)
  let _ ← someFact (name ++ `roots) rootOp (← small (← valueOfSome rootOp))
  let _ ← boolFact (name ++ `covers) (mkApp2 (mkConst ``evidenceCovers) ctx dict)
  let op := mkApp3 (mkConst ``extendBinders?) (field ``TypedSource.owner srcOf) ctx
    (field ``TypedSource.inputs srcOf)
  let mut lexical := ctx
  for binder in ← elements inputData do
    lexical ← mkAppM ``SourceSemantics.Context.withLocal #[lexical, field ``TypedBinder.id binder,
      field ``TypedBinder.scheme binder, field ``TypedBinder.schemeRequirements binder]
  let parameters ← dataDef (name ++ `parameters) lexical
  let _ ← someFact (name ++ `extendsInputs) op parameters
  let rules := #[#[← fact (name ++ `source_eq) srcOf src],
    #[← fact (name ++ `inputs) inputs inputData],
    #[← fact (name ++ `resultType) (field ``BodyInstance.resultType body)
      (← small (field ``BodyInstance.resultType body))]]
  let nodes ← smallElements (field ``TypedSource.nodes src)
  let mut b : Build := ⟨name, p, dict, src, parameters, nodes, rules, {}⟩
  let original := specialized.appArg!
  let subst := specialized.getAppArgs[0]!
  let oldNodes ← Load.nodeTerms original.constName!
  for i in [:nodes.size] do b ← lookup b original subst oldNodes[i]! nodes[i]! i
  for site in ← smallElements (field ``sites src) do b ← prepareSite b site
  return ⟨name, b.rules, isFunction, (← read).base.constName!⟩

/-- The body in `FromIntegerMethodSelected`. Builtin Int contributes no trait
assumptions. The implementation and method contribute their own predicates. -/
def fromIntegerBodyInstance (p : SourceSemantics.Program) (impl : ProgramImplementationSignature)
    (method : ProgramImplMethodSignature) (definition : MethodDefinition)
    (subst : TypeSystem.ParameterSubstitution) : BodyInstance where
  context := declarationContext p.signatures definition.body.owner []
    ((impl.wherePredicates ++ method.wherePredicates).map (ProgramPredicate.applyParameters subst))
    (definition.body.solvedRequirements.map (StructuralSubstitution.applySolvedRequirement subst))
  source := StructuralSubstitution.applyTypedSource subst definition.body.source
  resultType := subst.apply definition.body.resultType

private def prepare (name owner : Name) (p types evidence : Expr) (library : Load.Loaded)
    (signatureOnly : Bool) : GenM (Option Prepared) := do
  let sig := mkConst (owner ++ `signature)
  let defn := mkConst (owner ++ `definition)
  let types ← small types
  let count := (← elements types).size
  let dict ← dataDef (name ++ `evidence) (← small evidence) true
  let function := (← inferType sig).isConstOf ``ProgramFunctionSignature
  let (body, subst) ← if function then do
    let params := field ``ConstrainedDeclarationScheme.parameters (field ``ProgramFunctionSignature.scheme sig)
    unless (← elements (← small params)).size == count do throwError "wrong number of function type arguments"
    let inst ← dataDef (name ++ `instantiation) (← small (mkApp2 (mkConst ``instantiate) sig types)) true
    if signatureOnly then return none
    let body ← dataDef (name ++ `body) (mkApp3 (mkConst ``functionBodyInstance) p defn inst) true
    let _ ← someFact (name ++ `instance_eq) (mkApp2 (mkConst ``functionInstance?) p inst) body
    pure (body, field ``DeclarationInstantiation.parameterSubstitution inst)
  else do
    if signatureOnly then throwError "prepare a method at its loaded definition"
    let some (_, impl, _) := library.library.methodFunctions.find? fun (fn, _, _) =>
      Load.leanName library.namespaceName fn == owner | throwError "no loaded method {owner}"
    let some (_, implSig) := library.library.implementations.find? (·.1 == impl)
      | throwError "missing implementation {impl}"
    let impl := mkConst (Load.leanName library.namespaceName impl ++ `signature)
    let params ← elements (← small (field ``ProgramImplementationSignature.parameters impl))
    let own ← elements (← small (field ``ProgramImplMethodSignature.typeParameters sig))
    unless params.size + own.size == count do throwError "wrong number of method type arguments"
    let subst ← mkAppM ``List.zip #[Load.listExpr (mkConst ``TypeSystem.TypeParameterId) (params ++ own), types]
    let subst ← small subst
    let body ← match implSig.head.trait with
      | .builtin .int => pure (mkApp5 (mkConst ``fromIntegerBodyInstance) p impl sig defn subst)
      | .declaration trait => do
        let some (_, traitId) := library.ids.find? (·.1 == Load.idPlaceholder trait)
          | throwError "missing trait for {owner}"
        let entry := mkApp4 (mkConst ``MethodEntry.mk) impl (mkConst (traitId.getPrefix ++ `signature)) sig defn
        pure (mkApp3 (mkConst ``methodBodyInstance) p entry subst)
    pure (← dataDef (name ++ `body) body true, subst)
  let src := mkApp2 (mkConst ``StructuralSubstitution.applyTypedSource) subst (mkConst (owner ++ `source))
  return some (← prepareBody name p body dict src function)

/-- Prepare a loaded definition at explicit type arguments and a closed dictionary.
A signature supplies just the call identity. `C.contract["method"]` obtains the definition
from the contract's source-function table. The optional program is the base of the extensions. -/
syntax "solcore_prepare " ident ("[" str "]")? " as " ident (" in " ident)? (" at " term)?
  (" with " term)? : command

elab_rules : command
  | `(solcore_prepare $id:ident $[[$methodName:str]]? as $label:ident $[in $program:ident]? $[at $tys:term]?
       $[with $ev:term]?) => do
    let entry ← liftTermElabM do
      let constant ← realizeGlobalConstNoOverloadWithInfo id
      let ns := (← getCurrNamespace) ++ label.getId
      let constant ← match methodName with
        | none => pure constant
        | some name => do
          let contract := mkConst constant
          unless (← inferType contract).isConstOf ``Load.ContractInfo do
            throwErrorAt id "expected a loaded contract"
          let query := mkApp2 (mkConst ``Load.ContractInfo.sourceFunction?) contract (toExpr name.getString)
          let found ← whnf query
          unless found.isAppOf ``Option.some do throwErrorAt name "contract {constant} has no source function {name}"
          let result := found.appArg!
          let some decl := result.constName? | throwErrorAt name "expected a loaded function identity"
          Load.addFact (ns ++ `sourceFunction) (← mkEq query (← mkSome (← inferType result) result))
            (← reflSome result)
          pure (decl.getPrefix ++ `definition)
      let owner := constant.getPrefix
      unless constant.getString! == "definition" || constant.getString! == "signature" do
        throwErrorAt id "expected a loaded definition or function signature"
      let libraries := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf owner)
      let some lib := libraries.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
        | throwErrorAt id "no loaded library owns {constant}"
      let p ← match program with
        | some p => mkConst <$> realizeGlobalConstNoOverloadWithInfo p
        | none => pure (mkConst lib.program)
      let read (arg : Option Term) (type : Expr) : TermElabM Expr := do
        let stx ← match arg with | some arg => pure arg | none => `([])
        Term.elabTermAndSynthesize stx (some type) >>= instantiateMVars
      let types ← read tys (Load.listType (mkConst ``TypeSystem.Ty))
      let dict ← read ev (mkConst ``EvidenceEnvironment)
      withLocalDeclD `tail (mkConst ``SourceSemantics.Program) fun tail => do
        let program := mkApp2 (mkConst ``Program.extend) p tail
        (prepare ns owner program types dict lib (constant.getString! == "signature")).run ⟨p, tail, program⟩
    if let some entry := entry then modifyEnv (prepared.addEntry · entry)

end Solcore.Prove.Tactic
