import Solcore.Frontend.SourceInference.Types

/-!
# Inference resolution policy

Operator, overload and trait selection used by inference. Main declarations:
`SourceInference.Detail.withExpected`, `SourceInference.Detail.OperatorDispatch`.
-/

/-! Operator, overload, and trait selection used by source inference. -/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

def localFunctionsNamed (context : Context) (name : String) :
    List ProgramFunctionSignature :=
  context.signatures.functions.filter fun signature =>
    signature.name == name &&
      decide (signature.id.moduleId = context.scope.currentModule)

def signaturesForDeclarations (context : Context)
    (declarations : List ProgramDeclaration) : List ProgramFunctionSignature :=
  declarations.filterMap fun declaration =>
    context.signatures.functions.find? fun signature =>
      decide (signature.id = declaration.id)

def functionsNamed (context : Context) (name : String) :
    Except Error (List ProgramFunctionSignature) :=
  let localCandidates := localFunctionsNamed context name
  if !localCandidates.isEmpty then
    .ok localCandidates
  else
    match buildProgramImports context.environment context.scope.currentModule with
    | .error errors => .error (.importVisibility errors)
    | .ok visibility =>
        .ok (signaturesForDeclarations context (visibility.valuesNamed name))

/-- The builtin a name denotes: one of the 26 that an import of upstream's `std.opcodes` binds
the name to, or std's `panic`, which an import of `std` binds (`importedBuiltin?`), then a bare
compiler function (`builtinFunctionNamed?`). A name bound to one of `std.opcodes`' other functions
denotes none, so it is refused where it is used. -/
def builtinNamed? (context : Context) (name : String) : Option BuiltinFunctionId :=
  match context.environment.profile with
  | .fullSource =>
      match builtinFunctionNamed? name with
      | some (.fixedFromWord _) => none
      | other => other
  | .compiler =>
    match buildProgramImports context.environment context.scope.currentModule with
    | .ok visibility =>
        match visibility.builtinsNamed name with
        | [] => builtinFunctionNamed? name
        | function :: _ => importedBuiltin? function
    | .error _ => builtinFunctionNamed? name

/-- The builtin an operator calls: one of the 26 that an import of upstream's `std.opcodes` binds
the operator's function name to, where upstream calls the function in scope
(`binaryCallsFunctionInScope`, `unaryCallsFunctionInScope`). Upstream's other operators are
trait methods or builtins, which no import reaches. -/
def operatorBuiltin? (context : Context) (callsInScope : Bool) (name : String) :
    Option BuiltinFunctionId :=
  if callsInScope then
    match buildProgramImports context.environment context.scope.currentModule with
    | .ok visibility =>
        match visibility.builtinsNamed name with
        | [] => none
        | function :: _ => (WordOpcode.ofName? function).map .wordOpcode
    | .error _ => none
  else none

/-- The builtin a qualified name denotes: one of the 26 under a namespace path that an import of
upstream's `std.opcodes` gives the module (`ProgramImports.builtinNamespaces`), or that a user
module's import names because the module re-exports it, or std's `panic` under a plain or
namespace import of `std` (`ProgramImports.builtinQualified`). A
name of one of its other functions denotes none, so it is refused where it is used. -/
def qualifiedBuiltinNamed? (context : Context) (namespacePath : List String) (name : String) :
    Option BuiltinFunctionId :=
  match buildProgramImports context.environment context.scope.currentModule with
  | .ok visibility =>
      if visibility.builtinNamespaces.contains namespacePath then
        (WordOpcode.ofName? name).map .wordOpcode
      else
        match visibility.builtinQualified.find? fun (path, publicName, _) =>
            path == namespacePath && publicName == name with
        | some (_, _, function) => importedBuiltin? function
        | none => none
  | .error _ => none

def qualifiedFunctionsNamed (context : Context)
    (namespacePath : List String) (name : String) :
    Except Error (Option (List ProgramFunctionSignature)) :=
  match buildProgramImports context.environment context.scope.currentModule with
  | .error errors => .error (.importVisibility errors)
  | .ok visibility =>
      if !visibility.hasNamespaceRoot namespacePath then
        .ok none
      else
        match visibility.namespacePathTargets namespacePath with
        | [] => .ok (some [])
        | [_] =>
            -- A `std.opcodes` function the module re-exports is no function of the program: the
            -- builtin answers for it (`qualifiedBuiltinNamed?`).
            if (visibility.valuesInNamespacePathNamed namespacePath name).isEmpty &&
                visibility.builtinQualified.any (fun (path, publicName, _) =>
                  path == namespacePath && publicName == name) then
              .ok none
            else
              .ok (some (signaturesForDeclarations context
                (visibility.valuesInNamespacePathNamed namespacePath name)))
        | modules => .error (.ambiguousImportedNamespace
            (String.intercalate "." namespacePath) modules)

def traitCandidates (context : Context) (name : String) :
    Except Error (List ProgramDeclaration) :=
  match context.environment.localTraitsNamed context.scope.currentModule name with
  | localCandidates@(_ :: _) => .ok localCandidates
  | [] =>
      match buildProgramImports context.environment context.scope.currentModule with
      | .error errors => .error (.importVisibility errors)
      | .ok visibility => .ok (visibility.traitsNamed name)

def conventionalTraitWithArity? (context : Context) (name : String)
    (arity : Nat) :
    Except Error (Option Resolved.DeclarationId) := do
  let candidates := (← traitCandidates context name).filter fun declaration =>
    declaration.genericParameters.length == arity
  match candidates with
  | [] => .ok none
  | [candidate] => .ok (some candidate.id)
  | _ => .error (.ambiguousOperatorTrait name (candidates.map (·.id)))

/-- Distinct declarations in their first order. -/
private def distinctDeclarations (seen : List Resolved.DeclarationId) :
    List ProgramDeclaration → List ProgramDeclaration
  | [] => []
  | declaration :: rest =>
      if seen.any (fun id => decide (id = declaration.id)) then distinctDeclarations seen rest
      else declaration :: distinctDeclarations (declaration.id :: seen) rest

/-- The traits a module sees by their declared name: its own trait of that name, else the imported
ones whose declaration bears it, under whatever name an import gives them, since an import alias
gives a trait a second name and not a second meaning. -/
def declaredTraitCandidates (context : Context) (name : String) :
    Except Error (List ProgramDeclaration) :=
  match context.environment.localTraitsNamed context.scope.currentModule name with
  | localCandidates@(_ :: _) => .ok localCandidates
  | [] =>
      match buildProgramImports context.environment context.scope.currentModule with
      | .error errors => .error (.importVisibility errors)
      | .ok visibility => .ok (distinctDeclarations [] (visibility.traits.filterMap fun imported =>
          if imported.declaration.name == some name then some imported.declaration else none))

/-- An operator's trait, by its declared name (`declaredTraitCandidates`): `+` means the declared
`Add` whatever a scope calls it, and a trait imported as `Add` under another declared name is not
it. -/
def operatorTrait? (context : Context) (name : String) :
    Except Error (Option Resolved.DeclarationId) := do
  let candidates := (← declaredTraitCandidates context name).filter fun declaration =>
    declaration.genericParameters.length == 1
  match candidates with
  | [] => .ok none
  | [candidate] => .ok (some candidate.id)
  | _ => .error (.ambiguousOperatorTrait name (candidates.map (·.id)))

structure CoercionEdge where
  source : Ty
  target : Ty
  predicate : ProgramPredicate
  methodPredicates : List ProgramPredicate := []
  deriving Repr, DecidableEq

/-- One not-yet-committed edge selected by coercion search.  Requirement IDs
are allocated only after the whole path has been selected. -/
structure PlannedCoercionStep where
  source : Ty
  target : Ty
  predicate : ProgramPredicate
  methodPredicates : List ProgramPredicate := []
  deriving Repr, DecidableEq

namespace PlannedCoercionPath

/-- Check exact endpoints and adjacency before stable requirement identities
are allocated by `commitCoercionPlan`. -/
def isValid (source target : Ty) : List PlannedCoercionStep → Bool
  | [] => source == target
  | step :: rest =>
      step.source == source &&
        match rest with
        | [] => step.target == target
        | _ => isValid step.target target rest

end PlannedCoercionPath

structure CoercionPath where
  current : Ty
  visited : List Ty
  steps : List PlannedCoercionStep
  deriving Repr, DecidableEq

/-- Outgoing edges whose evidence is unique, plus inconclusive edges retained
only as a fallback diagnostic if every viable frontier is exhausted. -/
structure CoercionEdges where
  viable : List CoercionEdge := []
  blocked : List Error := []

structure CoercionExpansion where
  paths : List CoercionPath := []
  blocked : List Error := []

/-- The optional named method catalog used to attach caller-owned predicates
to every coercion edge.  Empty legacy marker traits remain usable by the
inference-only graph; executable linking still requires `coerce`. -/
structure CoercionMethodProfile where
  trait : Resolved.DeclarationId
  parameters : List TypeParameterId
  method : ProgramTraitMethodSignature

def coercionMethodProfile? (context : Context)
    (trait : Resolved.DeclarationId) :
    Except Error (Option CoercionMethodProfile) := do
  let signature ← match context.signatures.trait? trait with
    | some signature => pure signature
    | none => throw (.missingCoercionTraitCatalog trait)
  unless signature.parameters.length = 2 do
    throw (.coercionTraitArityMismatch trait 2 signature.parameters.length)
  match signature.methods.filter fun method => method.name == "coerce" with
  | [] => pure none
  | [method] => pure (some {
      trait
      parameters := signature.parameters
      method
    })
  | methods => throw (.duplicateCoercionTraitMethod trait methods.length)

/-- The `coerce` method's predicates at one source and target, where the method
has the coercion's signature: the source to the target, and no type parameters
of its own, as a coercion records no type arguments. -/
def coercionMethodPredicates (profile : Option CoercionMethodProfile)
    (source target : Ty) : Except Error (List ProgramPredicate) := do
  let some profile := profile | pure []
  let substitution : ParameterSubstitution :=
    profile.parameters.zip [source, target]
  let actualParameters := profile.method.parameterTypes.map substitution.apply
  let actualReturns := profile.method.returnTypes.map substitution.apply
  let expectedParameters := [source]
  let expectedReturns := [target]
  unless actualParameters = expectedParameters &&
      actualReturns = expectedReturns && profile.method.typeParameters.isEmpty do
    throw (.coercionTraitMethodSignatureMismatch profile.trait
      expectedParameters actualParameters expectedReturns actualReturns)
  pure (profile.method.wherePredicates.map
    (ProgramPredicate.applyParameters substitution))

def typeHasParameter : Ty → Bool
  | .parameter _ => true
  | .variable _
  | .constructor _
  | .error => false
  | .application left right
  | .function left right
  | .product left right
  | .mapping left right => typeHasParameter left || typeHasParameter right
  | .proxy inner
  | .comptime inner => typeHasParameter inner

def isGroundCoercionTarget (type : Ty) : Bool :=
  type.freeVariables.isEmpty && !typeHasParameter type

def coercionRuleEdge? (trait : Resolved.DeclarationId) (source : Ty)
    (rule : ProgramImplRule) : Option CoercionEdge := do
  if rule.head.trait != trait then none else pure ()
  let freshened := TypedTraitResolution.freshenRuleFor rule {
    trait
    subject := source
    arguments := [source]
  }
  let freshTarget ← match freshened.head.arguments with
    | [target] => some target
    | _ => none
  let substitution ← (Unification.unify [{
    left := freshened.head.subject
    right := source
  }]).toOption
  if substitution.domain.any source.freeVariables.contains then none else pure ()
  let target := substitution.apply freshTarget
  if !isGroundCoercionTarget target then none else pure ()
  pure {
    source
    target
    predicate := { trait, subject := source, arguments := [target] }
  }

def assumptionCoercionEdges (context : Context) (state : State)
    (trait : Resolved.DeclarationId) (source : Ty) : List CoercionEdge :=
  context.assumptions.filterMap fun assumption =>
    let predicate := applyPredicate state assumption
    if predicate.trait != trait || predicate.subject != source then
      none
    else
      match predicate.arguments with
      | [target] =>
          if isGroundCoercionTarget target then some { source, target, predicate }
          else none
      | _ => none

def coercionEdges (context : Context) (state : State)
    (profile : Option CoercionMethodProfile)
    (trait : Resolved.DeclarationId) (source : Ty) :
    Except Error (List CoercionEdge) := do
  let edges :=
    ((context.signatures.implRules.filterMap (coercionRuleEdge? trait source)) ++
      assumptionCoercionEdges context state trait source).eraseDups
  edges.mapM fun edge => do
    let methodPredicates ←
      coercionMethodPredicates profile edge.source edge.target
    pure { edge with methodPredicates }

def coercionEvidenceViable (context : Context) (state : State)
    (predicate : ProgramPredicate) (methodPredicates : List ProgramPredicate) :
    Except Error Bool := do
  match solvePredicate context state predicate with
  | .error (.noTraitImplementation _) => pure false
  | .error error => throw error
  | .ok _ =>
      match solvePredicates context state methodPredicates with
      | .ok _ => pure true
      | .error (.noTraitImplementation _) => pure false
      | .error error => throw error

def viableCoercionEdges (context : Context) (state : State) :
    List CoercionEdge → CoercionEdges
  | [] => {}
  | edge :: rest =>
      let tail := viableCoercionEdges context state rest
      match coercionEvidenceViable context state edge.predicate
          edge.methodPredicates with
      | .ok true => { tail with viable := edge :: tail.viable }
      | .ok false => tail
      | .error error => { tail with blocked := error :: tail.blocked }

def expandCoercionPath (context : Context) (state : State)
    (profile : Option CoercionMethodProfile)
    (trait : Resolved.DeclarationId) (path : CoercionPath) :
    Except Error CoercionExpansion := do
  let candidates := (← coercionEdges context state profile trait path.current).filter
    fun edge => !path.visited.contains edge.target
  let edges := viableCoercionEdges context state
    candidates
  pure {
    paths := edges.viable.map fun edge => {
      current := edge.target
      visited := path.visited ++ [edge.target]
      steps := path.steps ++ [{
        source := edge.source
        target := edge.target
        predicate := edge.predicate
        methodPredicates := edge.methodPredicates
      }]
    }
    blocked := edges.blocked
  }

def expandCoercionPaths (context : Context) (state : State)
    (profile : Option CoercionMethodProfile)
    (trait : Resolved.DeclarationId) :
    List CoercionPath → Except Error CoercionExpansion
  | [] => pure {}
  | path :: rest =>
      do
      let head ← expandCoercionPath context state profile trait path
      let tail ← expandCoercionPaths context state profile trait rest
      pure {
        paths := head.paths ++ tail.paths
        blocked := head.blocked ++ tail.blocked
      }

def finishCoercionSearch (blocked : List Error) :
    Except Error (Option (List PlannedCoercionStep)) :=
  match blocked with
  | error :: _ => .error error
  | [] => .ok none

def selectCoercionPath (source target : Ty)
    (paths : List CoercionPath) :
    Except Error (Option (List PlannedCoercionStep)) :=
  match (paths.filter fun path => path.current == target).eraseDups with
  | [] => .ok none
  | [path] => .ok (some path.steps)
  | first :: second :: _ =>
      .error (.ambiguousCoercion source target first.visited second.visited)

/-- Breadth-first search for a unique shortest coercion path. The fuel is an
edge bound, not a recursion guard: one additional expansion distinguishes
ordinary exhaustion from an explicitly truncated search. -/
def searchCoercionPaths (context : Context) (state : State)
    (profile : Option CoercionMethodProfile)
    (trait : Resolved.DeclarationId) (source target : Ty) :
    Nat → List CoercionPath → List Error →
      Except Error (Option (List PlannedCoercionStep))
  | 0, frontier, blocked => do
      let beyond ← expandCoercionPaths context state profile trait frontier
      if beyond.paths.isEmpty then
        finishCoercionSearch (blocked ++ beyond.blocked)
      else throw (.coercionDepthLimit source target context.coercionDepth)
  | fuel + 1, frontier, blocked => do
      let next ← expandCoercionPaths context state profile trait frontier
      match ← selectCoercionPath source target next.paths with
      | some predicates => pure (some predicates)
      | none => do
          let blocked := blocked ++ next.blocked
          if next.paths.isEmpty then finishCoercionSearch blocked
          else
            searchCoercionPaths context state profile trait source target fuel
              next.paths blocked

/-- Prefer the direct obligation, then search concrete intermediate types.
Returning the unsolved direct predicate preserves the existing final error when
the bounded graph has neither a path nor an inconclusive edge. -/
def coercionPlan? (context : Context) (state : State)
    (source target : Ty) :
    Except Error (Option (List PlannedCoercionStep)) := do
  match ← conventionalTraitWithArity? context "Coerce" 2 with
  | none => pure none
  | some trait =>
      let profile ← coercionMethodProfile? context trait
      let direct : ProgramPredicate := {
        trait
        subject := source
        arguments := [target]
      }
      let methodPredicates ← coercionMethodPredicates profile source target
      let directStep : PlannedCoercionStep := {
        source
        target
        predicate := direct
        methodPredicates
      }
      match coercionEvidenceViable context state direct methodPredicates with
      | .ok true => pure (some [directStep])
      | .ok false =>
          match ← searchCoercionPaths context state profile trait source target
              context.coercionDepth [{
                current := source
                visited := [source]
                steps := []
              }] [] with
          | some steps => pure (some steps)
          | none => pure (some [directStep])
      | .error error => throw error

/-- Allocate requirement identities for a selected coercion path in path
order.  Search itself is pure, so rejected overload candidates never consume
identities in the committed state. -/
def commitCoercionPlan : State → List PlannedCoercionStep →
    List CoercionStep × State
  | state, [] => ([], state)
  | state, step :: rest =>
      let (requirement, state) :=
        state.addRequirementWithId step.predicate
      let (methodRequirements, state) :=
        state.addRequirementsWithIds step.methodPredicates
      let (steps, state) := commitCoercionPlan state rest
      ({
        requirement
        methodRequirements
        source := step.source
        target := step.target
      } :: steps, state)

def isOpenIntegerLiteralTarget (state : State)
    (origins : List IntegerLiteralOrigin) (type : Ty) : Bool :=
  match state.resolve type with
  | .variable _ => origins.any fun origin =>
      decide (state.resolve (.variable origin.metavariable) = state.resolve type)
  | _ => false

/-- An operator with no source-level catalog may postpone direct builtin
selection only while its operand is the open target of a relevant literal. -/
def isDeferredBuiltinOperatorTarget (state : State)
    (hasOpenLiteralOperand : Bool) (builtin type : Ty) : Bool :=
  builtin == Ty.word && hasOpenLiteralOperand &&
    match state.resolve type with
    | .variable _ => true
    | _ => false

/-- `integer` shares the literal-facing operator surface with Word during
source checking, but remains staged and is still rejected by Core lowering. -/
def isStagedIntegerOperatorTarget (state : State)
    (hasOpenLiteralOperand : Bool) (builtin type : Ty) : Bool :=
  builtin == Ty.word && state.resolve type == Ty.integer &&
    hasOpenLiteralOperand

/-- The target language deliberately mixes trait-backed operators with ordinary
named functions from its standard prelude.  Keeping that distinction in one
table prevents inference and executable linking from inventing incompatible
operator traits independently. -/
inductive OperatorDispatch where
  | traitMethod (traitName methodName : String)
  | function (name : String)
  deriving Repr, DecidableEq

def binaryOperatorDispatch : Syntax.BinaryOp → OperatorDispatch
  | .multiply => .traitMethod "Mul" "mul"
  | .divide => .traitMethod "Div" "div"
  | .modulo => .traitMethod "Mod" "mod"
  | .add => .traitMethod "Add" "add"
  | .subtract => .traitMethod "Sub" "sub"
  -- Shifts never dispatch to a program's trait: upstream's `Shl` and `Shr`
  -- take two parameters, and inference types shifts before dispatch.
  | .shiftLeft => .function "shl"
  | .shiftRight => .function "shr"
  | .bitAnd => .traitMethod "BitAnd" "band"
  | .bitXor => .traitMethod "BitXor" "bxor"
  | .bitOr => .traitMethod "BitOr" "bor"
  | .less => .function "lt"
  | .greater => .traitMethod "Ord" "gt"
  | .lessEqual => .function "le"
  | .greaterEqual => .function "ge"
  | .equal => .traitMethod "Eq" "eq"
  | .notEqual => .function "ne"
  -- `&&` and `||` are builtins whatever a program declares or imports, as upstream's are: they
  -- short-circuit and take `bool` operands. No declaration or import binds the names `&&` and
  -- `||`, so inference never selects a function for them.
  | .logicalAnd => .function "&&"
  | .logicalOr => .function "||"
  | .uncheckedAdd => .traitMethod "UncheckedAdd" "add"
  | .uncheckedSubtract => .traitMethod "UncheckedSub" "sub"
  | .uncheckedMultiply => .traitMethod "UncheckedMul" "mul"
  | .uncheckedDivide => .traitMethod "UncheckedDiv" "div"
  | .uncheckedModulo => .traitMethod "UncheckedMod" "mod"

def unaryOperatorDispatch : Syntax.UnaryOp → OperatorDispatch
  | .logicalNot => .function "not"
  | .bitNot => .traitMethod "BitNot" "bnot"
  -- No loaded program keeps a prefix `-` (`Syntax.Unchecked.mark`), and
  -- `inferUnaryOperator` rejects one; no declaration is named `-`.
  | .negate => .function "-"

/-- Whether upstream's binary operator calls the function its name denotes in scope, with a bool
expected: `!=`, `<`, `<=` and `>=` call `ne`, `lt`, `le` and `ge`. Upstream's others are trait
methods, and `&&` and `||` are builtins. -/
def binaryCallsFunctionInScope : Syntax.BinaryOp → Bool
  | .notEqual | .less | .lessEqual | .greaterEqual => true
  | _ => false

/-- Whether upstream's unary operator calls the function its name denotes in scope, with the
operator's expected type: `!` calls `not`. Upstream's `~` is a trait method. -/
def unaryCallsFunctionInScope : Syntax.UnaryOp → Bool
  | .logicalNot => true
  | _ => false

def binaryResultIsBool : Syntax.BinaryOp → Bool
  | .less | .greater | .lessEqual | .greaterEqual
  | .equal | .notEqual | .logicalAnd | .logicalOr => true
  | _ => false

def binaryBuiltinType : Syntax.BinaryOp → Ty
  | .logicalAnd | .logicalOr => .bool
  | _ => .word

/-- The type an operand of a binary operator is inferred against: `bool` for `&&` and `||`, whose
operands upstream infers at `bool` (`ok_and_or_bool_operands`), so a leading dot's `.true` and
`.false` are the booleans there; none for every other operator, whose operands are inferred on
their own. -/
def logicalOperandExpected : Syntax.BinaryOp → Option Ty
  | .logicalAnd | .logicalOr => some .bool
  | _ => none

/-- What holds of `bool` holds of every type an operand is inferred against. -/
theorem logicalOperandExpected_forall {property : Ty → Prop} (operator : Syntax.BinaryOp)
    (bool : property .bool) : ∀ type ∈ logicalOperandExpected operator, property type := by
  intro type member
  unfold logicalOperandExpected at member
  split at member
  all_goals cases member
  all_goals exact bool

/-- The binary operators that are builtins on a fixed-width integer type, with
both operands of that type: `==`, `!=`, `& | ^`, the orderings, checked
`+ - * / %` and, in an `unchecked` block, unchecked `+ - * / %`. On canonical
words they are Word's, except the orderings on the signed types, which compare
the integers the words stand for, the checked arithmetic, which panics outside
the type's range or on a zero divisor, and the unchecked arithmetic, which
wraps to the type's width and panics on a zero divisor. -/
def fixedBinaryOperator (operator : Syntax.BinaryOp) : Ty → Bool
  | .constructor (.builtin (.fixed _)) =>
      match operator with
      | .equal | .notEqual | .bitAnd | .bitXor | .bitOr
      | .less | .greater | .lessEqual | .greaterEqual
      | .add | .subtract | .multiply | .divide | .modulo
      | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply | .uncheckedDivide
      | .uncheckedModulo => true
      | _ => false
  | _ => false

/-- The unary operators that are builtins on a fixed-width integer type: `~`.
It is Word's `~` on the signed types and on `uint256`, and keeps the low `N`
bits on the other unsigned types. -/
def fixedUnaryOperator (operator : Syntax.UnaryOp) : Ty → Bool
  | .constructor (.builtin (.fixed _)) =>
      match operator with
      | .bitNot => true
      | .logicalNot | .negate => false
  | _ => false

@[simp] theorem fixedUnaryOperator_logicalNot (operand : Ty) :
    fixedUnaryOperator .logicalNot operand = false := by
  unfold fixedUnaryOperator
  split <;> rfl

/-- The type constructor of a compound assignment's operand type at a target
type. Compound assignment takes the target's type where its binary operator is
a builtin there: `+= -= *= /= %=` (checked), their unchecked forms in a block
(which wrap), `&= |= ^=` (Word's on canonical words) and `<<= >>=` at a
fixed-width integer type. Elsewhere the compound operators are Word's. A
shift's amount is not this operand: it is typed on its own
(`inferAssignedValueFuel`), and this type is the shift's value, the target itself. -/
def compoundOperandConstructor (operator : Syntax.ValueAssignOp) : Ty → TypeSystem.TypeConstructorId
  | .constructor (.builtin (.fixed type)) =>
      match operator with
      | .add | .subtract | .multiply | .divide | .modulo | .bitAnd | .bitXor | .bitOr
      | .shiftLeft | .shiftRight
      | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply | .uncheckedDivide
      | .uncheckedModulo => .builtin (.fixed type)
      | _ => .builtin .word
  | _ => .builtin .word

/-- The compound operators that take a fixed-width integer target's type:
checked `+= -= *= /= %=`, their unchecked forms, `&= |= ^=`, and `<<= >>=`,
whose value is the target. -/
def compoundTakesTargetType : Syntax.ValueAssignOp → Bool
  | .add | .subtract | .multiply | .divide | .modulo | .bitAnd | .bitXor | .bitOr
  | .shiftLeft | .shiftRight
  | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply | .uncheckedDivide
  | .uncheckedModulo => true
  | _ => false

/-- Whether a compound assignment is `<<=` or `>>=`, whose amount is typed on
its own, as upstream's rewrite of `x <<= n` to `x = x << n` types it. -/
def isShiftAssign : Syntax.ValueAssignOp → Bool
  | .shiftLeft | .shiftRight => true
  | _ => false

/-- The operand type of a compound assignment at a target type, built from
`compoundOperandConstructor`. While the target's type is still open, an
operator of `compoundTakesTargetType` takes that open type, so the target and
the operand share it, and finalization checks the type it resolves to
(`compoundTargetFits`). The other compound operators are Word's at once. -/
def compoundOperandType (operator : Syntax.ValueAssignOp) (target : Ty) : Ty :=
  match target with
  | .variable _ =>
      if compoundTakesTargetType operator then target
      else .constructor (compoundOperandConstructor operator target)
  | _ => .constructor (compoundOperandConstructor operator target)

/-- The operand type is the open target's own type, or the constructor's. -/
theorem compoundOperandType_cases (operator : Syntax.ValueAssignOp) (target : Ty) :
    (compoundOperandType operator target = target ∧ (∃ id, target = .variable id) ∧
        compoundTakesTargetType operator = true) ∨
      compoundOperandType operator target =
        .constructor (compoundOperandConstructor operator target) := by
  match target with
  | .variable id =>
      by_cases takes : compoundTakesTargetType operator = true
      · exact .inl ⟨by simp [compoundOperandType, takes], ⟨id, rfl⟩, takes⟩
      · exact .inr (by simp [compoundOperandType, takes])
  | .parameter _ | .constructor _ | .application _ _ | .function _ _ | .product _ _
  | .mapping _ _ | .proxy _ | .comptime _ | .error => exact .inr rfl

/-- At a target type that is not a variable, the operand type is the
constructor's. -/
theorem compoundOperandType_of_not_variable {operator : Syntax.ValueAssignOp} {target : Ty}
    (closed : ∀ id, target ≠ .variable id) :
    compoundOperandType operator target =
      .constructor (compoundOperandConstructor operator target) := by
  rcases compoundOperandType_cases operator target with ⟨_, ⟨id, open_⟩, _⟩ | closedEq
  · exact absurd open_ (closed id)
  · exact closedEq

/-- The operand type has no variable that its target type lacks. -/
theorem compoundOperandType_variablesBelow {operator : Syntax.ValueAssignOp}
    {target : Ty} {next : Nat} (below : target.VariablesBelow next) :
    (compoundOperandType operator target).VariablesBelow next := by
  rcases compoundOperandType_cases operator target with ⟨openEq, _, _⟩ | closedEq
  · rw [openEq]
    exact below
  · rw [closedEq]
    exact Ty.variablesBelow_constructor _ _

/-- The operand type at an operand type is that operand type. -/
theorem compoundOperandConstructor_idem (operator : Syntax.ValueAssignOp) (target : Ty) :
    compoundOperandConstructor operator (compoundOperandType operator target) =
      compoundOperandConstructor operator target := by
  cases target with
  | constructor id =>
      cases id with
      | builtin builtin => cases builtin <;> cases operator <;> rfl
      | _ => cases operator <;> rfl
  | _ => cases operator <;> rfl

/-- The operand type at the operand type is the operand type. -/
theorem compoundOperandType_idem (operator : Syntax.ValueAssignOp) (target : Ty) :
    compoundOperandType operator (compoundOperandType operator target) =
      compoundOperandType operator target := by
  rcases compoundOperandType_cases operator target with ⟨openEq, _, _⟩ | closedEq
  · rw [openEq, openEq]
  · rw [closedEq]
    show Ty.constructor (compoundOperandConstructor operator
      (.constructor (compoundOperandConstructor operator target))) = _
    rw [← closedEq, compoundOperandConstructor_idem, closedEq]

/-- Whether a type is a shift's value type: `word` or one of the twelve
fixed-width integer types. -/
def shiftValueFits : Ty → Bool
  | .constructor (.builtin .word) => true
  | .constructor (.builtin (.fixed _)) => true
  | _ => false

/-- Whether a type is a shift amount's type: `word` or an unsigned one of the
twelve types, which upstream's `ShiftAmount` instances cover. -/
def shiftAmountFits : Ty → Bool
  | .constructor (.builtin .word) => true
  | .constructor (.builtin (.fixed type)) => !type.signed
  | _ => false

/-- Whether a type is a memory array read's index type: `word` or one of the
twelve fixed-width integer types, which upstream's read takes as
`Typedef<word>`. -/
def arrayIndexFits : Ty → Bool
  | .constructor (.builtin .word) => true
  | .constructor (.builtin (.fixed _)) => true
  | _ => false

/-- The type an in-place `~` unifies its target with. Upstream reads `x ~=` as
`x = ~x`, so the target keeps its own type: an open target keeps it and waits,
as step 7b's compound targets do, and a fixed-width integer type is its own.
Any other type is `word`'s, as before. Finalization checks the type the target
resolves to (`bitNotTargetFits`). -/
def bitNotTargetType (target : Ty) : Ty :=
  match target with
  | .variable _ => target
  | .constructor (.builtin (.fixed _)) => target
  | _ => .constructor (.builtin .word)

/-- The bit-not target type is the target itself or `word`. -/
theorem bitNotTargetType_cases (target : Ty) :
    bitNotTargetType target = target ∨
      bitNotTargetType target = .constructor (.builtin .word) := by
  unfold bitNotTargetType
  split
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

/-- The bit-not target type has no variable that its target type lacks. -/
theorem bitNotTargetType_variablesBelow {target : Ty} {next : Nat}
    (below : target.VariablesBelow next) :
    (bitNotTargetType target).VariablesBelow next := by
  rcases bitNotTargetType_cases target with same | word
  · rw [same]
    exact below
  · rw [word]
    exact Ty.variablesBelow_constructor _ _

/-- Whether an in-place `~` target's final type takes `~` as a builtin: `word`
or one of the twelve fixed-width integer types, upstream's `BitNot` instances.
An open target, `integer`, `bool` and any other type fail, as upstream defines no
`BitNot` instance for them. -/
def bitNotTargetFits : Ty → Bool
  | .constructor (.builtin .word) => true
  | .constructor (.builtin (.fixed _)) => true
  | _ => false

/-- A value assignment's target type takes its operator once inference is
done: `=` takes any type, and a compound operator a type at which its operand
type is the target's own, `word` or, for `compoundTakesTargetType`, a
fixed-width integer type. A target that is still open, `integer`, or any other
type fails. Finalization checks every assignment, since an open target's type
is known only then. -/
def compoundTargetFits (operator : Syntax.ValueAssignOp) (type : Ty) : Bool :=
  match operator with
  | .equal => true
  | _ => decide (Ty.constructor (compoundOperandConstructor operator type) = type)

/-- The builtin operand type of a binary operator at one operand type: the
operand itself when it is a fixed-width integer type that takes the operator
as a builtin (`fixedBinaryOperator`), and `binaryBuiltinType` otherwise. -/
def binaryBuiltinTypeAt (operator : Syntax.BinaryOp) (operand : Ty) : Ty :=
  if fixedBinaryOperator operator operand then operand else binaryBuiltinType operator

/-- Select the exact trait method assigned to an operator spelling.  Program
signature construction rejects duplicate method names, but keeping the
cardinality check here makes inference reject malformed or independently
assembled catalogs instead of silently selecting one entry. -/
def exactOperatorTraitMethod (context : Context)
    (trait : Resolved.DeclarationId) (methodName : String) :
    Except Error (ProgramTraitSignature × ProgramTraitMethodSignature) := do
  let signature ← match context.signatures.trait? trait with
    | some signature => pure signature
    | none => throw (.missingOperatorTraitCatalog trait)
  match signature.methods.filter fun method => method.name == methodName with
  | [] => throw (.missingOperatorTraitMethod trait methodName)
  | [method] => pure (signature, method)
  | methods => throw (.duplicateOperatorTraitMethod trait methodName methods.length)

/-- The operator occurrence owns both selection of the primary trait and the
named method's declaration-ordered local obligations.  Operator traits have
one source parameter, so instantiating it with the inferred operand closes the
trait method's predicates, which a caller proves and among which, with its
implementation's own, an implementation method's predicates must be.
The instantiated parameter and result lists must also match the operator's
fixed source-level signature, and the method has no type parameters of its
own, as an operator records no type arguments. -/
def operatorTraitPredicates (context : Context)
    (trait : Resolved.DeclarationId) (methodName : String) (operand : Ty)
    (expectedParameters expectedReturns : List Ty) :
    Except Error (List ProgramPredicate) := do
  let (signature, method) ←
    exactOperatorTraitMethod context trait methodName
  unless signature.parameters.length = 1 do
    throw (.operatorTraitArityMismatch trait 1 signature.parameters.length)
  let substitution : ParameterSubstitution :=
    signature.parameters.zip [operand]
  let actualParameters := method.parameterTypes.map substitution.apply
  let actualReturns := method.returnTypes.map substitution.apply
  unless actualParameters = expectedParameters &&
      actualReturns = expectedReturns && method.typeParameters.isEmpty do
    throw (.operatorTraitMethodSignatureMismatch trait methodName
      expectedParameters actualParameters expectedReturns actualReturns)
  let primary : ProgramPredicate := {
    trait
    subject := operand
    arguments := []
  }
  pure (primary :: method.wherePredicates.map
    (ProgramPredicate.applyParameters substitution))

/-- Operator inference result together with the obligations introduced by the
operator occurrence itself. -/
structure OperatorInferenceResult where
  type : Ty
  requirements : List RequirementId
  state : State

/-- Whether an operator is `<<` or `>>`. -/
def isShiftOperator : Syntax.BinaryOp → Bool
  | .shiftLeft | .shiftRight => true
  | _ => false

/-- Whether an operator's left operand, resolved, may call its trait's method where Lean's
profile cannot type it: a type at which no builtin operator stands and which no literal leaves
open, such as a program's data type, a type parameter or a product. A builtin type, a variable
and a comptime type keep the operator's own form. -/
def operatorMethodCallOperand : Ty → Bool
  | .variable _ => false
  | .constructor (.builtin _) => false
  | .comptime _ => false
  | _ => true

/-- Whether a trait's method is Lean's operator profile at an operand, as
`operatorTraitPredicates` requires: one parameter, no type parameters of the method's own, `arity`
parameters of the operand's type, and one result of that type, or `bool` for a comparison. A
method with own type parameters is called as a method, which records its type arguments. -/
def operatorProfileFits (signature : ProgramTraitSignature) (method : ProgramTraitMethodSignature)
    (arity : Nat) (resultIsBool : Bool) (operand : Ty) : Bool :=
  let substitution : ParameterSubstitution := signature.parameters.zip [operand]
  signature.parameters.length == 1 && method.typeParameters.isEmpty &&
    method.parameterTypes.map substitution.apply == List.replicate arity operand &&
    method.returnTypes.map substitution.apply == [if resultIsBool then Ty.bool else operand]

/-- The method an operator calls where Lean's profile cannot type it, as upstream reads every
operator as a call of the trait method it names: the method `methodName` of the one trait the
module declares or imports under the declared name `traitName`, of any number of parameters,
where the left operand is a type no builtin operator takes (`operatorMethodCallOperand`) and,
with `profiled`, the trait is not Lean's profile: one parameter whose method takes `arity`
operands of the operand's type and gives that type, or `bool` for a comparison, as
`operatorTraitPredicates` requires. None keeps the operator's own form, with its builtins and its
refusals. -/
def operatorMethodCall? (context : Context) (traitName methodName : String) (arity : Nat)
    (resultIsBool profiled : Bool) (operand : Ty) :
    Except Error (Option (ProgramTraitSignature × ProgramTraitMethodSignature)) := do
  if operatorMethodCallOperand operand then
    match ← declaredTraitCandidates context traitName with
    | [declaration] =>
        match context.signatures.trait? declaration.id with
        | some signature =>
            match signature.methods.filter fun method => method.name == methodName with
            | [method] =>
                if profiled && operatorProfileFits signature method arity resultIsBool operand then
                  pure none
                else
                  pure (some (signature, method))
            | _ => pure none
        | none => pure none
    | _ => pure none
  else
    pure none

/-- The method a binary operator calls where Lean's profile cannot type it
(`operatorMethodCall?`): `Shl.bshl` and `Shr.bshr` for the shifts, which Lean's own form never
dispatches to a trait, whatever their trait's shape, and the trait method of an operator that
dispatches to one outside Lean's profile. -/
def binaryOperatorMethodCall? (context : Context) (operator : Syntax.BinaryOp) (operand : Ty) :
    Except Error (Option (ProgramTraitSignature × ProgramTraitMethodSignature)) :=
  match operator with
  | .shiftLeft => operatorMethodCall? context "Shl" "bshl" 2 false false operand
  | .shiftRight => operatorMethodCall? context "Shr" "bshr" 2 false false operand
  | _ =>
      match binaryOperatorDispatch operator with
      | .traitMethod traitName methodName =>
          operatorMethodCall? context traitName methodName 2 (binaryResultIsBool operator) true
            operand
      | .function _ => pure none

/-- The method a unary operator calls where Lean's profile cannot type it
(`operatorMethodCall?`): `BitNot.bnot` outside Lean's profile. -/
def unaryOperatorMethodCall? (context : Context) (operator : Syntax.UnaryOp) (operand : Ty) :
    Except Error (Option (ProgramTraitSignature × ProgramTraitMethodSignature)) :=
  match unaryOperatorDispatch operator with
  | .traitMethod traitName methodName =>
      operatorMethodCall? context traitName methodName 1 false true operand
  | .function _ => pure none

/-- What an operator's method is: the one method of its name of one of the catalog's traits. -/
theorem operatorMethodCall?_some {context : Context} {traitName methodName : String}
    {arity : Nat} {resultIsBool profiled : Bool} {operand : Ty}
    {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : operatorMethodCall? context traitName methodName arity resultIsBool profiled operand =
      .ok (some (signature, method))) :
    signature ∈ context.signatures.traits ∧
      signature.methods.filter (fun candidate => candidate.name == methodName) = [method] := by
  unfold operatorMethodCall? at found
  split at found
  · simp only [bind, Except.bind] at found
    split at found
    · cases found
    · split at found
      · split at found
        · rename_i signature' traitFound
          split at found
          · rename_i method' methods
            split at found
            · cases found
            · cases found
              exact ⟨List.mem_of_find?_eq_some traitFound, methods⟩
          · cases found
        · cases found
      · cases found
  · cases found

theorem binaryOperatorMethodCall?_some {context : Context} {operator : Syntax.BinaryOp}
    {operand : Ty} {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : binaryOperatorMethodCall? context operator operand = .ok (some (signature, method))) :
    signature ∈ context.signatures.traits ∧
      ∃ name, signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold binaryOperatorMethodCall? at found
  split at found
  · exact ⟨(operatorMethodCall?_some found).1, _, (operatorMethodCall?_some found).2⟩
  · exact ⟨(operatorMethodCall?_some found).1, _, (operatorMethodCall?_some found).2⟩
  · split at found
    · exact ⟨(operatorMethodCall?_some found).1, _, (operatorMethodCall?_some found).2⟩
    · cases found

theorem unaryOperatorMethodCall?_some {context : Context} {operator : Syntax.UnaryOp}
    {operand : Ty} {signature : ProgramTraitSignature} {method : ProgramTraitMethodSignature}
    (found : unaryOperatorMethodCall? context operator operand = .ok (some (signature, method))) :
    signature ∈ context.signatures.traits ∧
      ∃ name, signature.methods.filter (fun candidate => candidate.name == name) = [method] := by
  unfold unaryOperatorMethodCall? at found
  split at found
  · exact ⟨(operatorMethodCall?_some found).1, _, (operatorMethodCall?_some found).2⟩
  · cases found

/-- The arithmetic operators of an `unchecked` block. -/
def isUncheckedOperator : Syntax.BinaryOp → Bool
  | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply | .uncheckedDivide
  | .uncheckedModulo => true
  | _ => false

/-- Whether a binary operator with an open literal operand may wait for its
operands' type (or take the staged `integer` path). An unchecked operator
never takes `integer`, since upstream defines no unchecked instance for it:
on an `integer` operand it dispatches as on any other closed type, and an open
operand that later becomes `integer` is rejected by finalization
(`validateUncheckedOperand`). -/
def binaryDefers (operator : Syntax.BinaryOp) (hasOpenLiteralOperand : Bool) (state : State)
    (operand : Ty) : Bool :=
  hasOpenLiteralOperand && !(isUncheckedOperator operator && state.resolve operand == .integer)

/-- Away from the unchecked operators every open literal operand defers. -/
theorem binaryDefers_of_not_unchecked {operator : Syntax.BinaryOp}
    (notUnchecked : ¬ isUncheckedOperator operator = true) (hasOpenLiteralOperand : Bool)
    (state : State) (operand : Ty) :
    binaryDefers operator hasOpenLiteralOperand state operand = hasOpenLiteralOperand := by
  simp [binaryDefers, Bool.eq_false_iff.mpr notUnchecked]

/-- Select a binary operator's builtin, deferred or trait meaning once its
operands share a type. -/
def binaryOperatorTail (context : Context) (operator : Syntax.BinaryOp) (left : Ty)
    (hasOpenLiteralOperand : Bool) (state : State) :
    Except Error OperatorInferenceResult := do
  let operand := state.resolve left
  -- The twelve fixed-width integer types take `==`, `!=`, `& | ^`, the
  -- orderings and checked and unchecked `+ - * / %` as builtins
  -- (`fixedBinaryOperator`).
  if fixedBinaryOperator operator operand then
    pure {
      type := if binaryResultIsBool operator then .bool else operand
      requirements := []
      state
    }
  else
    let builtin := binaryBuiltinType operator
    if operand = builtin then
      pure {
        type := if binaryResultIsBool operator then .bool else builtin
        requirements := []
        state
      }
    else
      match binaryOperatorDispatch operator with
      | .function name =>
          if isDeferredBuiltinOperatorTarget state hasOpenLiteralOperand
                builtin operand ||
              isStagedIntegerOperatorTarget state hasOpenLiteralOperand
                builtin operand then
            pure {
              type := if binaryResultIsBool operator then .bool else operand
              requirements := []
              state
            }
          else
            throw (.unknownVariable name)
      | .traitMethod traitName methodName =>
          match ← operatorTrait? context traitName with
          | some trait =>
              let result := if binaryResultIsBool operator then .bool else operand
              let predicates ←
                operatorTraitPredicates context trait methodName operand
                  [operand, operand] [result]
              let (requirements, state) :=
                state.addRequirementsWithIds predicates
              pure {
                type := result
                requirements
                state
              }
          | none =>
              if isDeferredBuiltinOperatorTarget state hasOpenLiteralOperand
                    builtin operand ||
                  isStagedIntegerOperatorTarget state hasOpenLiteralOperand
                    builtin operand then
                pure {
                  type := if binaryResultIsBool operator then .bool else operand
                  requirements := []
                  state
                }
              else
                throw (.operatorNotSupported traitName operand)

def inferBinaryOperator (context : Context) (operator : Syntax.BinaryOp)
    (left right : Ty) (expected : Option Ty)
    (integerLiterals : List IntegerLiteralOrigin) (state : State) :
    Except Error OperatorInferenceResult := do
  if isShiftOperator operator then
    -- A shift types its value and its amount on their own, as upstream's
    -- two-parameter `Shl<t, n>` and `Shr<t, n>` do, and its result has the
    -- value's type. Both wait for their types: an open literal among them
    -- defaults to `uint256` as an operator use, and finalization checks them
    -- (`validateShiftOperands`). Shifts never dispatch to a program's
    -- one-parameter traits.
    return { type := state.resolve left, requirements := [], state }
  let hasOpenLiteralOperand :=
    isOpenIntegerLiteralTarget state integerLiterals left ||
      isOpenIntegerLiteralTarget state integerLiterals right
  let state ← unify state left right
  let state ← match expected with
    | some expected =>
        let operand := state.resolve left
        if binaryResultIsBool operator || operand.freeVariables.isEmpty ||
            !hasOpenLiteralOperand then
          pure state
        else
          unify state operand expected
    | none => pure state
  binaryOperatorTail context operator left
    (binaryDefers operator hasOpenLiteralOperand state (state.resolve left)) state

def inferUnaryOperator (context : Context) (operator : Syntax.UnaryOp)
    (operandType : Ty) (expected : Option Ty)
    (integerLiterals : List IntegerLiteralOrigin) (state : State) :
    Except Error OperatorInferenceResult := do
  let hasOpenLiteralOperand :=
    isOpenIntegerLiteralTarget state integerLiterals operandType
  let state ← match expected with
    | some expected =>
        let operand := state.resolve operandType
        if operator == .logicalNot || operand.freeVariables.isEmpty ||
            !hasOpenLiteralOperand then
          pure state
        else
          unify state operand expected
    | none => pure state
  let operand := state.resolve operandType
  -- `~` on the fixed-width integer types where it is Word's
  -- (`fixedUnaryOperator`) is a builtin too.
  if fixedUnaryOperator operator operand then
    pure { type := operand, requirements := [], state }
  -- A prefix `-` reaches no typing rule: `Syntax.Unchecked.mark` folds it into
  -- a literal or reads it as `0 - e` before inference.
  else if operator = .negate then
    throw (.operatorNotSupported "-" operand)
  else
    let builtin := match operator with
      | .logicalNot => Ty.bool
      | .bitNot | .negate => Ty.word
    if operand = builtin then
      pure { type := builtin, requirements := [], state }
    else
      match unaryOperatorDispatch operator with
      | .function name =>
          if isDeferredBuiltinOperatorTarget state hasOpenLiteralOperand
                builtin operand ||
              isStagedIntegerOperatorTarget state hasOpenLiteralOperand
                builtin operand then
            pure {
              type := if operator == .logicalNot then .bool else operand
              requirements := []
              state
            }
          else
            throw (.unknownVariable name)
      | .traitMethod traitName methodName =>
          match ← operatorTrait? context traitName with
          | some trait =>
              let result := if operator == .logicalNot then .bool else operand
              let predicates ←
                operatorTraitPredicates context trait methodName operand
                  [operand] [result]
              let (requirements, state) :=
                state.addRequirementsWithIds predicates
              pure {
                type := result
                requirements
                state
              }
          | none =>
              if isDeferredBuiltinOperatorTarget state hasOpenLiteralOperand
                    builtin operand ||
                  isStagedIntegerOperatorTarget state hasOpenLiteralOperand
                    builtin operand then
                pure {
                  type := if operator == .logicalNot then .bool else operand
                  requirements := []
                  state
                }
              else
                throw (.operatorNotSupported traitName operand)

/-- Expected-type checking result for one exact source occurrence. -/
structure ExpectationResult where
  expression : InferredExpression
  coercions : List CoercionStep
  state : State

def withExpected (context : Context) (state : State)
    (actual : InferredExpression) : Option Ty →
    Except Error ExpectationResult
  | none => .ok {
      expression := { actual with type := state.resolve actual.type }
      coercions := []
      state
    }
  | some expected =>
      match state.inference.unify actual.type expected with
      | .ok inference =>
          let state := { state with inference }
          .ok {
            expression := { actual with type := state.resolve expected }
            coercions := []
            state
          }
      | .error error =>
          match error with
          | .mismatch _ _ => do
              let source := state.resolve actual.type
              let target := state.resolve expected
              match ← coercionPlan? context state source target with
              | none => throw (.unification error)
              | some plan =>
                  let (coercions, state) := commitCoercionPlan state plan
                  pure {
                    expression := { actual with type := target }
                    coercions
                    state
                  }
          | _ => throw (.unification error)

def candidateWithExpected (context : Context) (state : State)
    (actual : InferredExpression) (expected : Option Ty) :
    Except Error (Option ExpectationResult) :=
  match withExpected context state actual expected with
  | .ok result => .ok (some result)
  | .error (.unification (.mismatch _ _)) => .ok none
  | .error error => .error error

def functionParts? : Ty → Option (Ty × Ty)
  | .function parameter result => some (parameter, result)
  | _ => none

/-- Recover the source-level parameter list from its bundled function type.

The source arity is authoritative. In particular, an arity-one function keeps a
product parameter intact instead of treating its components as separate call
arguments. -/
def parameterTypesForArity? : Nat → Ty → Option (List Ty)
  | 0, parameter => if parameter = .unit then some [] else none
  | 1, parameter => some [parameter]
  | arity + 2, .product parameter rest => do
      let parameters ← parameterTypesForArity? (arity + 1) rest
      pure (parameter :: parameters)
  | _ + 2, _ => none

structure ExpressionCoercions where
  expression : ExpressionId
  coercions : List CoercionStep
  deriving Repr, BEq, DecidableEq

structure ArgumentFitResult where
  state : State
  cost : Nat
  coercions : List ExpressionCoercions

def fitArguments (context : Context) :
    State → List InferredExpression → List Ty →
      Except Error (Option ArgumentFitResult)
  | state, [], [] => .ok (some { state, cost := 0, coercions := [] })
  | state, argument :: arguments, parameter :: parameters => do
      match ← candidateWithExpected context state argument (some parameter) with
      | none => pure none
      | some fitted =>
          let headCost := fitted.coercions.length
          match ← fitArguments context fitted.state arguments parameters with
          | none => pure none
          | some tail =>
              pure (some {
                state := tail.state
                cost := headCost + tail.cost
                coercions := {
                  expression := argument.id
                  coercions := fitted.coercions
                } :: tail.coercions
              })
  | _, _, _ => .ok none

def validateCandidatePredicates (context : Context) (state : State) :
    List ProgramPredicate → Except Error Unit
  | [] => .ok ()
  | predicate :: rest => do
      let normalized := applyPredicate state predicate
      if (TypedTraitResolution.predicateVariables normalized).isEmpty then
        let _ ← solvePredicate context state normalized
        validateCandidatePredicates context state rest
      else
        validateCandidatePredicates context state rest

def validateCandidateIntegerLiterals (context : Context) (state : State) :
    List IntegerLiteralOrigin → Except Error Bool
  | [] => .ok false
  | origin :: rest => do
      let requirement ← match state.requirements.find? fun requirement =>
          requirement.id == origin.requirement with
        | some requirement => pure requirement
        | none => throw (.missingIntegerLiteralRequirement
            origin.expression origin.requirement)
      let expected := ProgramSignatures.builtinIntPredicate
        (.variable origin.metavariable)
      if requirement.predicate != expected then
        throw (.integerLiteralRequirementPredicateMismatch
          origin.expression origin.requirement expected requirement.predicate)
      let target := state.resolve (.variable origin.metavariable)
      let deferred := match target with
        | .variable _ => true
        | _ => false
      if !deferred then
        let _ ← solvePredicate context state requirement.predicate
      let tailDeferred ← validateCandidateIntegerLiterals context state rest
      pure (deferred || tailDeferred)

structure CandidateAttemptResult where
  instantiation : DeclarationInstantiation
  result : InferredExpression
  argumentCoercions : List ExpressionCoercions
  callCoercions : List CoercionStep
  signatureRequirements : List RequirementId
  hasDeferredIntegerLiterals : Bool
  state : State
  cost : Nat

def tryFunctionCandidate (context : Context)
    (arguments : List InferredExpression)
    (integerLiteralOrigins : List IntegerLiteralOrigin)
    (call : ExpressionId) (expected : Option Ty) (state : State)
    (signature : ProgramFunctionSignature) :
    Except Error (Option CandidateAttemptResult) :=
  let instantiated := signature.scheme.instantiate state.inference.next
  match functionParts? instantiated.body with
  | none => .ok none
  | some (parameter, result) => do
      match parameterTypesForArity? signature.parameterTypes.length parameter with
      | none => pure none
      | some parameters =>
          let inference := { state.inference with next := instantiated.next }
          let state := { state with inference }
          match ← fitArguments context state arguments parameters with
          | none => pure none
          | some fittedArguments =>
              match ← candidateWithExpected context fittedArguments.state
                  { id := call, type := result } expected with
              | none => pure none
              | some fittedResult =>
                  let resultCost := fittedResult.coercions.length
                  let hasDeferredIntegerLiterals ←
                    validateCandidateIntegerLiterals context fittedResult.state
                      integerLiteralOrigins
                  let state := fittedResult.state
                  validateCandidatePredicates context state
                    (instantiated.predicates ++
                      state.requirements.map (·.predicate))
                  let (signatureRequirements, state) :=
                    state.addRequirementsWithIds instantiated.predicates
                  let state :=
                    state.markDirectCallRequirements signatureRequirements
                  pure (some {
                    instantiation :=
                      DeclarationInstantiation.ofInstantiated signature instantiated
                    result := {
                      fittedResult.expression with
                      type := state.resolve fittedResult.expression.type
                    }
                    argumentCoercions := fittedArguments.coercions
                    callCoercions := fittedResult.coercions
                    signatureRequirements
                    hasDeferredIntegerLiterals
                    state
                    cost := fittedArguments.cost + resultCost
                  })

structure CandidateSuccess where
  signature : ProgramFunctionSignature
  attempt : CandidateAttemptResult

structure CandidateSearch where
  successes : List CandidateSuccess := []
  failures : List Error := []

def collectCandidateAttempts
    (attempt : ProgramFunctionSignature →
      Except Error (Option CandidateAttemptResult)) :
    List ProgramFunctionSignature → CandidateSearch
  | [] => {}
  | signature :: rest =>
      let tail := collectCandidateAttempts attempt rest
      match attempt signature with
      | .ok none => tail
      | .ok (some result) => {
          tail with successes := {
            signature
            attempt := result
          } :: tail.successes
        }
      | .error error => { tail with failures := error :: tail.failures }

def firstBlockingFailure? : List Error → Option Error
  | [] => none
  | error :: rest =>
      match error with
      | .noTraitImplementation _ => firstBlockingFailure? rest
      | _ => some error

def firstNoSolution? : List Error → Option Error
  | [] => none
  | error :: rest =>
      match error with
      | .noTraitImplementation _ => some error
      | _ => firstNoSolution? rest

def minimumCandidateCost : List CandidateSuccess → Option Nat
  | [] => none
  | success :: rest => some <| rest.foldl
      (fun cost candidate => min cost candidate.attempt.cost) success.attempt.cost

def bestCandidateSuccesses (successes : List CandidateSuccess) :
    List CandidateSuccess :=
  let ground := successes.filter fun success =>
    !success.attempt.hasDeferredIntegerLiterals
  let preferred := if ground.isEmpty then successes else ground
  match minimumCandidateCost preferred with
  | none => []
  | some cost => preferred.filter fun success => success.attempt.cost == cost

def selectCandidateSearch (name : String)
    (allCandidates : List ProgramFunctionSignature)
    (search : CandidateSearch) :
    Except Error CandidateAttemptResult :=
  match bestCandidateSuccesses search.successes with
  | [] =>
      match firstBlockingFailure? search.failures with
      | some error => .error error
      | none =>
          match firstNoSolution? search.failures with
          | some error => .error error
          | none => .error (.noMatchingOverload name (allCandidates.map (·.id)))
  | [success] =>
      match firstBlockingFailure? search.failures with
      | some error => .error error
      | none => .ok success.attempt
  | successes =>
      .error (.ambiguousOverload name
        (successes.map fun success => success.signature.id))

def selectFunctionCandidateFrom (context : Context) (name : String)
    (candidates : List ProgramFunctionSignature)
    (arguments : List InferredExpression)
    (integerLiteralOrigins : List IntegerLiteralOrigin)
    (call : ExpressionId) (expected : Option Ty) (state : State) :
    Except Error CandidateAttemptResult :=
  let search := collectCandidateAttempts
    (tryFunctionCandidate context arguments integerLiteralOrigins call expected
      state)
    candidates
  selectCandidateSearch name candidates search

def selectFunctionCandidate (context : Context) (name : String)
    (arguments : List InferredExpression)
    (integerLiteralOrigins : List IntegerLiteralOrigin)
    (call : ExpressionId) (expected : Option Ty) (state : State) :
    Except Error CandidateAttemptResult := do
  selectFunctionCandidateFrom context name (← functionsNamed context name)
    arguments integerLiteralOrigins call expected state

structure IndirectApplicationResult where
  result : InferredExpression
  argumentCoercions : List CoercionStep
  callCoercions : List CoercionStep
  state : State

/-- Apply an indirectly obtained function type.  The existing bundled-argument
acceptance behavior is preserved; any coercion of that bundle is attributed to
the call occurrence because there is no synthetic tuple expression node. -/
def applyFunctionType (context : Context) (call : ExpressionId)
    (calleeType : Ty) (arguments : List InferredExpression)
    (expected : Option Ty) (state : State) :
    Except Error IndirectApplicationResult :=
  let argumentType := Ty.productMany (arguments.map (·.type))
  match functionParts? (state.resolve calleeType) with
  | some (parameter, result) => do
      let fittedArgument ← withExpected context state
        { id := call, type := argumentType } (some parameter)
      let fittedResult ← withExpected context fittedArgument.state
        { id := call, type := result } expected
      pure {
        result := fittedResult.expression
        argumentCoercions := fittedArgument.coercions
        callCoercions := fittedResult.coercions
        state := fittedResult.state
      }
  | none => do
      let (resultType, state) := state.fresh
      let state ← unify state calleeType (.function argumentType resultType)
      let fittedResult ← withExpected context state
        { id := call, type := resultType } expected
      pure {
        result := fittedResult.expression
        argumentCoercions := []
        callCoercions := fittedResult.coercions
        state := fittedResult.state
      }

def calleeIdentifier? : Syntax.Expr → Option String
  | ⟨_, .identifier name⟩ => some name.value
  | ⟨_, .group inner⟩ => calleeIdentifier? inner
  | _ => none

def calleeNameComponents? : Syntax.Expr → Option (List String)
  | ⟨_, .identifier name⟩ => some [name.value]
  | ⟨_, .field base _ name⟩ => do
      let components ← calleeNameComponents? base
      pure (components ++ [name.value])
  | ⟨_, .group inner⟩ => calleeNameComponents? inner
  | _ => none

def calleeQualifiedIdentifier? (expression : Syntax.Expr) :
    Option (List String × String) := do
  let components ← calleeNameComponents? expression
  match components with
  | _ :: _ :: _ => some (components.dropLast, components.getLast!)
  | _ => none

/-- What a qualified value names (`qualifiedValueReference?`). -/
inductive QualifiedValueTarget where
  /-- One of `std.opcodes`' builtins (`qualifiedBuiltinNamed?`). -/
  | builtin (function : BuiltinFunctionId)
  /-- The one function of an imported module that a qualified call finds under the path
  (`qualifiedFunctionsNamed`). -/
  | declaration (signature : ProgramFunctionSignature)

/-- What a qualified value names, with the name it is written as, where no local binds the path's
root: the one function under the path that a qualified call of the name finds, as upstream
resolves a qualified name in a value as in a callee (`resolve_field_expr`), or else a builtin under
one of the namespace paths that stand for `std.opcodes` (`qualifiedBuiltinNamed?`). -/
def qualifiedValueReference? (context : Context) (state : State) (expression : Syntax.Expr) :
    Option (String × QualifiedValueTarget) :=
  match calleeQualifiedIdentifier? expression with
  | none => none
  | some (namespacePath, name) =>
      match namespacePath.head? with
      | none => none
      | some root =>
          match state.lookupBinder? root with
          | some _ => none
          | none =>
              let reference := String.intercalate "." (namespacePath ++ [name])
              match qualifiedFunctionsNamed context namespacePath name with
              | .ok (some [signature]) => some (reference, .declaration signature)
              | _ => (qualifiedBuiltinNamed? context namespacePath name).map
                  fun function => (reference, .builtin function)

end Solcore.Frontend.SourceInference.Detail
