import Solcore.Prove.Tactic.Prepare.Emit
import Solcore.Prove.Tactic.Prepare.Registry
import Solcore.Prove.Tactic.Sites
import Solcore.Prove.Tactic.Match
import Solcore.Prove.Tactic.Equations
import Solcore.Prove.Eval.MethodIndex

/-!
# Prepared bodies: the facts of each form

`solcore_prepare` walks a body's nodes once for their lookups (`lookup`), then its sites
(`Sites.lean`: each node with the binders in scope there) for the facts each form needs:

* a `let`, a `for` header's `let` and each pattern binder: the context after the binder
  (`bindOne`, one `contextN` per binder, shared by every node in its scope);
* a reference or a direct call to a declaration: its instantiation's checks and dictionary
  (`declarationFacts`), and for a call the callee's body;
* a method call: the implementation its evidence selects and the method's body there
  (`prepareMethod`);
* a lambda: its closures' frame, parameters and copied binders (`lambdaFacts`);
* a constructor and an integer literal: their static checks (`literalFacts`), and for a literal
  at a program's type its constant's type, or the `fromInteger` its requirement selects
  (`fromIntegerFacts`);
* a match: each arm's pattern code and binders, the arms compiled (`selectArms`), and for each
  arm one representative value's selection (`shapeFact`).

Each fact is a constant named after the node's index (`lookup3`, `valid5`, …) and enters the
body's run as a `Rule`.
-/

namespace Solcore.Prove.Tactic.Prepare
open Lean Meta
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Helpers

/-- A body being prepared: its name, program, dictionary, source, context after its inputs, its
nodes in constructor form, the rules found so far, and the context after each binder seen. -/
structure Build where
  name : Name
  program : Expr
  dict : Expr
  source : Expr
  context : Expr
  nodes : Array Expr
  rules : Array Rule := #[]
  contexts : Std.HashMap Expr Expr := {}

/-- The context after `binder` at `ctx`, and its fact `bindN`. Each generated context is shared
by all the nodes in its scope. -/
def bindOne (b : Build) (ctx binder : Expr) : GenM (Build × Expr × Name) := do
  let id := field ``TypedBinder.id binder
  let key ← loadedTerm id
  let some index ← getNatValue? key.appArg! | throwError "invalid binder {binder}"
  let n := numbered b.name "bind" index
  if let some next := b.contexts[key]? then return (b, next, n)
  let next ← dataDef (numbered b.name "context" index)
    (← mkAppM ``SourceSemantics.Context.withLocal #[ctx, id, field ``TypedBinder.scheme binder,
      field ``TypedBinder.schemeRequirements binder])
  let op := mkApp3 (mkConst ``extendBinder?) (field ``TypedSource.owner b.source) ctx binder
  let f ← someFact n op next
  return ({ b with contexts := b.contexts.insert key next, rules := b.rules.push (.fact f) }, next, f)

/-- The context after `binders`, from `ctx`, one `bindOne` each. -/
def bindAll (b : Build) (ctx : Expr) (binders : Array Expr) : GenM (Build × Expr) := do
  let mut state := b
  let mut ctx := ctx
  for binder in binders do
    let (next, extended, _) ← bindOne state ctx binder
    state := next
    ctx := extended
  return (state, ctx)

/-- `lookupN`: node `i` of the prepared source is `node`, by the loader's numbered lookup of the
original node `old` under the substitution; and the rules that run a statement or expression
there. -/
def lookup (b : Build) (original subst old node : Expr) (i : Nat) : GenM Build := do
  let (expr, raw) ← match_expr node with
    | Node.expression raw => pure (true, raw)
    | Node.statement raw => pure (false, raw)
    | _ => throwError "expected a node, got {node}"
  let id ← match_expr raw with
    | ExpressionNode.mk id _ _ _ _ _ _ => pure id
    | StatementNode.mk id _ _ _ => pure id
    | _ => throwError "expected a node in constructor form, got {raw}"
  let op := if expr then ``TypedSource.lookupExpression? else ``TypedSource.lookupStatement?
  let f := numbered b.name "lookup" i
  let lkp := if expr then ``Load.Numbered.lookupExpression? else ``Load.Numbered.lookupStatement?
  let lift := if expr then ``lookupExpression?_applyTypedSource else ``lookupStatement?_applyTypedSource
  let named := original.constName!.getPrefix
  let position ← mkSome (mkConst ``Node) old
  let base := mkAppN (mkConst lkp) #[mkConst (named ++ `requirements), original,
    mkConst (named ++ `numbered), mkNatLit i, old.appArg!, ← mkEqRefl position]
  let proof := mkAppN (mkConst lift) #[original, id, old.appArg!, base, subst]
  Load.addFact f (← mkEq (mkApp2 (mkConst op) b.source id) (← mkSome (← inferType raw) raw)) proof
  let run := if expr then ``evalExpression_of_lookup else ``evalStatement_of_lookup
  let rules := (b.rules.push (.fact f)).push (.apply run #[f])
  return { b with rules := if expr then rules else rules.push (.apply ``evalFunctionStatements_last #[f]) }

/-- Resolve the loaded position in the program that the user is preparing against. -/
def indexedEntry? (goal id name : Expr) : GenM (Option (Expr × Expr)) := do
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
def entrySelection (localCall : Expr) (selection := ``selectEntry?)
    (ofFacts := ``selectEntry?_of_facts) : MetaM (Expr × Expr) := do
  unless localCall.isAppOf selection do throwError "expected an evaluator method entry, got {localCall}"
  let application := mkAppN (mkConst ofFacts) localCall.getAppArgs
  let (args, _, conclusion) ← forallMetaTelescope (← inferType application)
  for arg in args do
    let type ← instantiateMVars (← inferType arg)
    if let some (_, lhs, rhs) := type.eq? then
      if rhs.hasExprMVar then
        let value ← loadedTerm (← valueOfSome lhs)
        unless ← isDefEq rhs (← mkSome (← inferType value) value) do
          throwError "inconsistent method specialization at {lhs}"
      arg.mvarId!.assign (← mkEqRefl (← instantiateMVars rhs))
  return (← instantiateMVars conclusion, ← instantiateMVars (mkAppN application args))

/-- Read the candidate from the row and its dictionary. The generated reflexivity proof
checks the full evidence validation against the program prefix. -/
def closedRow (b : Build) (ctx requirement : Expr) : GenM (Expr × Expr) := do
  let row ← loadedTerm (← valueOfSome (mkApp2 (mkConst ``findRequirement?) ctx requirement))
  let evidence := field ``SolvedRequirement.evidence row
  let closed ← valueOfSome (mkApp2 (mkConst ``closeEvidence?) b.dict (mkApp (mkConst ``predicateTraitEvidence) evidence))
  return (row, ← loadedTerm closed)

/-- `selectMethodN`: the method call `name` at node `i` selects the implementation its primary
requirement's evidence names, and runs that method's body (`methodN`) under its dictionary. -/
def prepareMethod (b : Build) (i : Nat) (ctx name types owned : Expr) : GenM Name := do
  let_expr List.cons _ primary rest := owned | throwError "method call lacks a primary requirement"
  let (row, closed) ← closedRow b ctx primary
  let_expr TraitEvidence.implementation goal implementation premises := closed
    | throwError "method evidence does not select an implementation"
  let_expr ProgramImplId.declaration id := implementation | throwError "method of a builtin implementation"
  let (entry, indexed) ← match ← indexedEntry? goal id name with
    | some indexed => pure indexed
    | none => do
      -- An explicit base outside the loader's catalog can still contain this entry.
      let entry ← loadedTerm (← valueOfSome (mkApp4 (mkConst ``methodEntry?) b.program goal id name))
      pure (entry, ← reflSome entry)
  let dispatch := mkAppN (mkConst ``selectMethod?_of_entry)
    #[b.program, ctx, b.dict, name, types, primary, rest, row, goal, id, premises, entry,
      ← reflSome row, ← reflSome closed, indexed]
  let dispatchEq ← inferType dispatch
  let some (_, lhs, localCall) := dispatchEq.eq? | throwError "invalid method selection equation"
  let (eq, proof) ← entrySelection localCall
  let some (_, _, rhs) := eq.eq? | throwError "invalid entry selection equation"
  let_expr Option.some _ pair := rhs | throwError "expected a selected method, got {rhs}"
  let_expr Prod.mk _ _ body dict := pair | throwError "expected a method body and its dictionary"
  let_expr methodBodyInstance _ _ subst := body | throwError "expected a method body instance"
  let instanceBody ← dataDef (numbered b.name "method" i) (mkApp3 (mkConst ``methodBodyInstance)
    b.program entry (← loadedTerm subst)) true
  let result ← mkAppM ``Prod.mk #[instanceBody, dict]
  fact (numbered b.name "selectMethod" i) lhs (← mkSome (← inferType result) result)
    (witness := ← mkEqTrans dispatch proof)

/-- The positions of a loaded `fromInteger` definition in the program of its library: its
implementation's and its own, as `Load.Loaded.methodIndex?` gives a trait's method's. -/
def integerIndices? (entry : Load.Loaded) (loaded : Array Load.Loaded) (constant : Name) :
    Option (Nat × Nat) := do
  let body ← entry.methods.findIdx? (fun n => Load.leanName entry.namespaceName n ++ `definition == constant)
  let name ← entry.methods[body]?
  let (_, implName, _) ← entry.library.methodFunctions.find? (·.1 == name)
  let impl ← entry.library.implementations.findIdx? (·.1 == implName)
  let under ← entry.under.mapM fun ns => loaded.find? (·.namespaceName == ns)
  return (under.foldl (fun n l => n + l.library.implementations.size) 0 + impl,
    under.foldl (fun n l => n + l.methods.size) 0 + body)

/-- The entry of the `fromInteger` of the implementation `id` and its certificate in the program
being prepared, from its positions in the loaded prefix. -/
def indexedIntegerEntry? (id : Expr) : GenM (Option (Expr × Expr)) := do
  let family ← read
  let libraries := Load.libraries.getState (← getEnv)
  let some base := libraries.find? (·.program == family.base.constName!) | return none
  let some impl := id.constName? | return none
  let definition := impl.getPrefix.str "fromInteger" ++ `definition
  let chain := base.under.push base.namespaceName
  let some (implIndex, bodyIndex) := libraries.findSome? (fun lib =>
    if chain.contains lib.namespaceName then integerIndices? lib libraries definition else none)
    | return none
  let implementation := mkConst (impl.getPrefix ++ `signature)
  let method := mkConst (definition.getPrefix ++ `signature)
  let defn := mkConst definition
  let entry := mkApp3 (mkConst ``IntegerEntry.mk) implementation method defn
  let ext := mkApp2 (mkConst ``Program.extends_extend) family.base family.tail
  let certificate := mkAppN (mkConst ``integerEntry?_of_indices)
    #[family.base, family.program, ext, mkConst (base.namespaceName ++ `distinct), entry,
      mkNatLit implIndex, mkNatLit bodyIndex, ← reflSome implementation, ← reflSome method,
      ← reflSome defn, ← mkEqRefl (mkApp (mkConst ``MethodDefinition.id) defn)]
  return some (entry, certificate)

/-- `selectFromIntegerN`: the literal or `Int.fromInteger` call at node `i` selects the
`fromInteger` of the implementation its requirement's evidence names, and runs that body
(`fromIntegerN`) under its dictionary. -/
def prepareFromInteger (b : Build) (i : Nat) (ctx requirement target : Expr) : GenM Name := do
  let predicate := mkApp (mkConst ``ProgramSignatures.builtinIntPredicate) target
  let closed ← loadedTerm (← valueOfSome
    (mkApp4 (mkConst ``produceEvidence?) ctx b.dict requirement predicate))
  let_expr TraitEvidence.implementation goal implementation premises := closed
    | throwError "a literal's evidence does not select an implementation"
  let_expr ProgramImplId.declaration id := implementation
    | throwError "a literal at a program's type with a builtin implementation"
  let (entry, indexed) ← match ← indexedIntegerEntry? id with
    | some indexed => pure indexed
    | none => do
      let entry ← loadedTerm (← valueOfSome (mkApp2 (mkConst ``integerEntry?) b.program id))
      pure (entry, ← reflSome entry)
  let dispatch := mkAppN (mkConst ``selectFromInteger?_of_entry)
    #[b.program, ctx, b.dict, requirement, target, goal, id, premises, entry, ← reflSome closed,
      indexed]
  let dispatchEq ← inferType dispatch
  let some (_, lhs, localCall) := dispatchEq.eq? | throwError "invalid fromInteger selection equation"
  let (eq, proof) ← entrySelection localCall ``selectIntegerEntry? ``selectIntegerEntry?_of_facts
  let some (_, _, rhs) := eq.eq? | throwError "invalid entry selection equation"
  let_expr Option.some _ pair := rhs | throwError "expected a selected fromInteger, got {rhs}"
  let_expr Prod.mk _ _ body dict := pair | throwError "expected a body and its dictionary"
  let_expr fromIntegerBodyInstance _ _ _ _ subst := body
    | throwError "expected a fromInteger body instance"
  let_expr IntegerEntry.mk impl method defn := entry | throwError "expected an integer entry"
  let instanceBody ← dataDef (numbered b.name "fromInteger" i)
    (mkApp5 (mkConst ``fromIntegerBodyInstance) b.program impl method defn (← loadedTerm subst)) true
  let result ← mkAppM ``Prod.mk #[instanceBody, dict]
  fact (numbered b.name "selectFromInteger" i) lhs (← mkSome (← inferType result) result)
    (witness := ← mkEqTrans dispatch proof)

/-- `validN` and `producesN`: a declaration's instantiation is valid at `ctx`, and its owned
requirements produce this dictionary. -/
def declarationFacts (b : Build) (i : Nat) (ctx inst owned : Expr) : GenM (Name × Name) := do
  let valid ← boolFact (numbered b.name "valid" i) (mkApp2 (mkConst ``declarationInstantiationValid) ctx inst)
  let op := mkApp4 (mkConst ``produceEnvironment?) ctx b.dict owned (field ``DeclarationInstantiation.predicates inst)
  let entries ← (← listLiteral owned).mapM fun requirement => do
    let (row, closed) ← closedRow b ctx requirement
    mkAppM ``Prod.mk #[← loadedTerm (field ``SolvedRequirement.predicate row), closed]
  let entryType ← mkAppM ``Prod #[mkConst ``ProgramPredicate, mkConst ``TraitEvidence]
  let produced ← someFact (numbered b.name "produces" i) op (Load.listExpr entryType entries)
  return (valid, produced)

/-- The facts a lambda's closures need: the frame, the parameters' context, and for each
binder in scope whether the closure copies it. A closure's frame does not depend on what it
captured, so one fact covers every closure of the lambda. The signatures agree by `rfl`. -/
def lambdaFacts (b : Build) (i : Nat) (ctx params : Expr) (locals : Array Expr) :
    GenM Build := do
  let n := numbered b.name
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
  let (b, extended) ← bindAll b ctx (← listLiteral params)
  let extend := mkApp3 (mkConst ``extendBinders?) owner ctx params
  let parameters ← someFact (n "closureParameters" i) extend extended
  let mut rules := b.rules.push (.apply ``closureStep_of_facts #[frame, parameters])
  let inputs ← listLiteral (← loadedTerm (field ``TypedSource.inputs b.source))
  for binder in inputs ++ locals do
    let index ← binderIndex binder
    let name := numbered b.name "copied" index
    if (← getEnv).contains name then continue
    let id ← loadedTerm (field ``TypedBinder.id binder)
    let op := mkApp2 (mkConst ``CaptureBinders.copiedBinder?) b.source id
    rules := rules.push (.fact (← fact name op (← loadedTerm (← whnf op))))
  return { b with rules }

/-- `evidence`: the literal's `Int` requirement holds at `ctx`; and `name`: its value, when it
reduces. A match arm's literal must reduce (`required`): the arm is selected by its value. -/
def literalFacts (evidence name : Name) (ctx literal res : Expr) (required := false) :
    GenM (Array Rule) := do
  let test := mkApp3 (mkConst ``requirementProves) ctx (field ``IntegerLiteralResolution.requirement res)
    (field ``ProgramSignatures.builtinIntPredicate (field ``IntegerLiteralResolution.targetType res))
  let mut rules : Array Rule := #[.fact (← boolFact evidence test)]
  let op := mkApp2 (mkConst ``integerLiteralValue?) literal res
  if let some value ← integerLiteralValue literal res then
    rules := rules.push (.fact (← someFact name op value))
  else if required then
    throwError "solcore_prepare: a match arm's integer literal has no value at this type:\
      {indentExpr op}"
  return rules

/-- The facts of a literal at a program's type, after `literalFacts`. With a constant: its type is
no builtin integer type (`carrierN`) and the constant has it (`constantN`). Otherwise: it has no
value of its own (`literalN`), its type is no builtin integer type (`carrierN`), its integer
(`integerN`) and the `fromInteger` it runs (`prepareFromInteger`). None at a builtin integer
type, where the run stops as before when the literal has no value. -/
def fromIntegerFacts (b : Build) (i : Nat) (ctx literal res : Expr) : GenM (Array Rule) := do
  let n := numbered b.name
  -- The constant as the document spells it, so the fact's statement is the run's.
  let constant ← whnf (field ``IntegerLiteralResolution.constant res)
  if constant.isAppOfArity ``Option.some 2 then
    -- A literal with a constant: its type is no builtin integer type, and the constant has it.
    let target ← loadedTerm (field ``IntegerLiteralResolution.targetType res)
    let notCarrier ← fact (n "carrier" i) (mkApp (mkConst ``integerLiteralCarrier) target)
      (mkConst ``Bool.false)
    let check (c : Expr) := mkApp3 (mkConst ``constantHasType) ctx c target
    -- For every word and integer leaf, as the run spells them; else (a leaf at a fixed-width
    -- type, whose check reads it) as the document does.
    let family ← read
    let typed ← try
        withConstantLeaves constant.appArg! fun vars c => (fact (n "constant" i) (check c)
          (mkConst ``Bool.true) vars).run family
      catch _ => boolFact (n "constant" i) (check constant.appArg!)
    return #[.fact notCarrier, .fact typed]
  let op := mkApp2 (mkConst ``integerLiteralValue?) literal res
  if (← integerLiteralValue literal res).isSome then return #[]
  let target ← loadedTerm (field ``IntegerLiteralResolution.targetType res)
  let carrier := mkApp (mkConst ``integerLiteralCarrier) target
  unless (← whnf carrier).isConstOf ``Bool.false do return #[]
  let noValue ← fact (n "literal" i) op (← mkNone (mkConst ``Value))
  let notCarrier ← fact (n "carrier" i) carrier (mkConst ``Bool.false)
  let raw ← loadedTerm (field ``IntegerLiteralResolution.rawValue res)
  let signed := mkApp2 (mkConst ``literalInteger?) literal raw
  -- The integer from the decoded spelling, as `literalInteger?` takes it; the kernel checks it.
  let some (some (negative, magnitude)) ← literalMagnitude? literal
    | throwError "solcore_prepare: a literal at a program's type has no integer:{indentExpr signed}"
  unless some magnitude == (← getNatValue? raw) do
    throwError "solcore_prepare: a literal at a program's type has no integer:{indentExpr signed}"
  let integer : Int := if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude
  let integerFact ← someFact (n "integer" i) signed (toExpr integer)
  let selected ← prepareFromInteger b i ctx (field ``IntegerLiteralResolution.requirement res)
    (field ``IntegerLiteralResolution.targetType res)
  return #[.fact noValue, .fact notCarrier, .fact integerFact, .fact selected]

/-- The facts of the expression node `node` (index `i`) at the context `ctx` of its site, with
the binders `locals` in scope. -/
def expression (b : Build) (i : Nat) (ctx node : Expr) (locals : Array Expr) :
    GenM Build := do
  let_expr ExpressionNode.mk _ _ _ form requirements coercions _ := node
    | throwError "expected an expression node, got {node}"
  let n := numbered b.name
  let owned ← loadedTerm (← valueOfSome (mkApp2 (mkConst ``ownedRequirements?) requirements coercions))
  let mut rules := b.rules
  match_expr form with
  | ExpressionForm.reference _ resolution =>
    if let some inst := resolution.app1? ``ReferenceResolution.declaration then
      let (valid, produced) ← declarationFacts b i ctx inst owned
      rules := (rules.push (.fact valid)).push (.fact produced)
  | ExpressionForm.call callee arguments resolution =>
    if let some resolved := resolution.app1? ``CallResolution.declaration then
      let inst ← dataDef (n "instantiation" i) resolved true
      let j ← occurrenceIndex callee
      let direct ← boolFact (n "direct" i) (mkApp2 (mkConst ``directCallee) b.nodes[j]!.appArg! inst)
      let (valid, produced) ← declarationFacts b i ctx inst owned
      let_expr DeclarationInstantiation.mk decl _ _ _ _ _ := resolved
        | throwError "expected a declaration instantiation, got {resolved}"
      if let some id := decl.constName? then
        let defn := id.getPrefix ++ `definition
        if (← getEnv).contains defn then
          let body ← dataDef (n "callee" i) (mkApp3 (mkConst ``functionBodyInstance)
            b.program (mkConst defn) inst) true
          let _ ← someFact (n "instance" i) (mkApp2 (mkConst ``functionInstance?) b.program inst) body
      rules := rules.push (.apply ``evalForm_directApply #[n "lookup" j, direct, valid, produced])
    else if let some metadata := resolution.app1? ``CallResolution.indirect then
      let empty ← fact (n "noCoercions" i) (field ``IndirectCallResolution.argumentCoercions metadata)
        (Load.listExpr (mkConst ``CoercionStep) #[])
      let arity ← fact (n "arity" i) (← mkAppM ``List.length #[arguments])
        (field ``IndirectCallResolution.argumentCount metadata)
      rules := rules.push (.indirectCall empty arity)
  | ExpressionForm.methodCall _ name types _ =>
    let f ← prepareMethod b i ctx name types owned
    rules := rules.push (.apply ``evalForm_methodCall #[f])
  | ExpressionForm.lambda params _ _ => return ← lambdaFacts b i ctx params locals
  | ExpressionForm.constructor inst _ =>
    rules := rules.push (.fact (← boolFact (n "constructor" i)
      (mkApp2 (mkConst ``constructorInstantiationValid) ctx inst)))
  | ExpressionForm.integerLiteral literal res =>
    rules := rules ++ (← literalFacts (n "literalEvidence" i) (n "literal" i) ctx literal res)
  | ExpressionForm.fromIntegerLiteral literal res =>
    rules := rules ++ (← literalFacts (n "literalEvidence" i) (n "literal" i) ctx literal res)
    rules := rules ++ (← fromIntegerFacts b i ctx literal res)
  | ExpressionForm.fromInteger _ target =>
    -- At a builtin integer type, its requirement's evidence (`literalEvidenceN`); at another type,
    -- that it is none (`carrierN`) and the `fromInteger` it runs (`prepareFromInteger`).
    let_expr List.cons _ requirement _ := owned
      | throwError "Int.fromInteger lacks its requirement"
    let target ← loadedTerm target
    let carrier := mkApp (mkConst ``integerLiteralCarrier) target
    if (← whnf carrier).isConstOf ``Bool.false then
      let notCarrier ← fact (n "carrier" i) carrier (mkConst ``Bool.false)
      let selected ← prepareFromInteger b i ctx requirement target
      rules := rules ++ #[.fact notCarrier, .fact selected]
    else
      let isCarrier ← fact (n "carrier" i) carrier (mkConst ``Bool.true)
      let evidence ← boolFact (n "literalEvidence" i) (mkApp3 (mkConst ``requirementProves) ctx
        requirement (mkApp (mkConst ``ProgramSignatures.builtinIntPredicate) target))
      rules := rules ++ #[.fact isCarrier, .fact evidence]
  | _ => pure ()
  return { b with rules }

/-- `packValues` of these values, in constructor form. -/
private def packed : List Expr → Expr
  | [] => mkConst ``Value.unit
  | [value] => value
  | first :: rest => mkApp2 (mkConst ``Value.product) first (packed rest)

/-- Read one representative value from a prefix pattern, putting a fresh value at each
binder and wildcard. A constructor with fields thus gives one law for all its payloads. -/
def caseValue (code vars : Array Expr) : MetaM (Option Expr) := do
  let mut stack : List Expr := []
  for i in (List.range code.size).reverse do
    let instruction := code[i]!
    -- The children on the stack are already values: only the root is built, so a child word
    -- numeral is not unfolded again.
    let pack (count : Expr) (shape : List Expr → MetaM Expr) : MetaM (Option (List Expr)) := do
      let some count ← getNatValue? count | return none
      if stack.length < count then return none
      return some ((← shape (stack.take count)) :: stack.drop count)
    let next ← match_expr instruction with
      | MatchPatternInstruction.wildcard => pure (some (vars[i]! :: stack))
      | MatchPatternInstruction.binder _ => pure (some (vars[i]! :: stack))
      | MatchPatternInstruction.boolLiteral value => pure (some (field ``Value.bool value :: stack))
      | MatchPatternInstruction.integerLiteral literal res =>
        pure (some ((← valueOfSome (mkApp2 (mkConst ``integerLiteralValue?) literal res)) :: stack))
      | MatchPatternInstruction.tuple count => pack count fun vs => pure (packed vs)
      | MatchPatternInstruction.constructor inst count => pack count fun vs => do
        return mkApp2 (mkConst ``Value.constructed) (← loadedTerm inst)
          (Load.listExpr (mkConst ``Value) vs.toArray)
      | _ => pure none
    let some next := next | return none
    stack := next
  return stack.head?

/-- `name`: the arm's representative value (`caseValue`) selects at `ctx` what it selects, for
every value at its binders and wildcards. None when the selection does not reduce, as an earlier
literal can still tell two values of this shape apart. -/
def shapeFact (name : Name) (ctx cases fallback instructions : Expr) :
    GenM (Option Name) := do
  let code ← listLiteral instructions
  withLocalDeclsD (code.mapIdx fun i _ => (Name.mkSimple s!"v{i}", fun _ => pure (mkConst ``Value)))
    fun vars => do
      let some value ← caseValue code vars | return none
      let op := mkApp4 (mkConst ``selectCase?) ctx value cases fallback
      let selected ← whnf op
      unless selected.isAppOf ``Option.some do return none
      let rhs ← loadedTerm selected
      let used := vars.filter fun v => value.containsFVar v.fvarId!
      return some (← fact name op rhs used)

/-- The facts of the match `m` at node `i`: its resolution (`matchN`), each arm's literal checks,
binders and representative selection, and `selectCaseN`, the arms compiled. -/
def prepareMatch (b : Build) (i : Nat) (ctx m : Expr) : GenM Build := do
  let_expr MatchResolution.mk scrutinee _ _ _ _ _ := m | throwError "expected a match resolution, got {m}"
  let j ← occurrenceIndex scrutinee
  let res ← dataDef (numbered b.name "match" i) m true
  let cases ← loadedTerm (field ``MatchResolution.cases m)
  let fallback ← loadedTerm (field ``MatchResolution.defaultBody m)
  let mut rules := b.rules.push (.matchWith res.constName! (numbered b.name "lookup" j))
  let mut codes := #[]
  let mut b := b
  let mut shapes : Array Rule := #[]
  for arm in ← listLiteral cases do
    let pattern := field ``TypedMatchCase.pattern arm
    let code ← loadedTerm (← valueOfSome (mkApp2 (mkConst ``patternCode) ctx pattern))
    let_expr Prod.mk _ _ _ instructions := code | throwError "expected a pattern's code, got {code}"
    let armName := numbered res.constName! "arm" codes.size
    if let some shape ← shapeFact (armName ++ `select) ctx cases fallback instructions then
      shapes := shapes.push (.fact shape)
    for (instruction, j) in (← listLiteral instructions).toList.zipIdx do
      let_expr MatchPatternInstruction.integerLiteral literal res := instruction | continue
      let name := numbered armName "literal" j
      rules := rules ++ (← literalFacts (name ++ `evidence) name ctx literal res (required := true))
    let binders ← loadedTerm (field ``CaptureBinders.patternBinders pattern)
    let (next, extended) ← bindAll b ctx (← listLiteral binders)
    b := next
    let extend := mkApp3 (mkConst ``extendBinders?) (field ``TypedSource.owner b.source) ctx binders
    rules := rules.push (.fact (← someFact (armName ++ `binders) extend extended))
    codes := codes.push (← mkAppM ``Prod.mk #[code, ← loadedTerm (field ``TypedMatchCase.body arm)])
  let compiled := Load.listExpr (mkConst ``Arm) codes
  let rule ← withLocalDeclD `value (mkConst ``Value) fun v => do
    let lhs := mkApp4 (mkConst ``selectCase?) ctx v cases fallback
    let rhs := mkApp4 (mkConst ``selectArms) ctx v compiled fallback
    fact (numbered b.name "selectCase" i) lhs rhs #[v]
  return { b with rules := rules.push (.fact rule) ++ shapes }

/-- The facts of one site: the node it names, at the context after the binders in scope there. -/
def prepareSite (b : Build) (site : Expr) : GenM Build := do
  let_expr Prod.mk _ _ tag scope := site | throwError "expected a site, got {site}"
  let i ← occurrenceIndex tag.appArg!
  let locals ← listLiteral scope
  let (b, ctx) ← bindAll b b.context locals
  let node := b.nodes[i]!.appArg!
  if tag.isAppOf ``NodeId.expression then return ← expression b i ctx node locals
  let_expr StatementNode.mk _ _ _ form := node | throwError "expected a statement node, got {node}"
  match_expr form with
  | StatementForm.matchWith m => prepareMatch b i ctx m
  | StatementForm.letDecl binder initializer =>
    let (b, _, f) ← bindOne b ctx binder
    let eq := if initializer.isAppOf ``Option.none then ``evalStatementForm_letUninitialized
      else ``evalStatementForm_letInitialized
    return { b with rules := b.rules.push (.apply eq #[f]) }
  | StatementForm.forLoop initializer _ post _ =>
    let mut b := b
    let mut inner := ctx
    for item in (← listLiteral initializer) ++ (← listLiteral post) do
      let_expr ForItemForm.letDecl binder value := item | continue
      let (next, extended, f) ← bindOne b inner binder
      inner := extended
      let eq := if value.isAppOf ``Option.none then ``evalForItem_letUninitialized
        else ``evalForItem_letInitialized
      b := { next with rules := next.rules.push (.apply eq #[f]) }
    return b
  | _ => return b

end Solcore.Prove.Tactic.Prepare
