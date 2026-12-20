import Solcore.Frontend.SourceArrayTypes
import Solcore.TypeSystem.Substitution

/-!
# Program type resolution

Resolution of source type expressions in a whole program. Main declarations: `ProgramTypeScope`,
`validateProgramTypeScope`, `ProgramTypeResolutionError`.
-/

/-!
Executable whole-program resolution of canonical source type expressions.

Unqualified names prefer a generic parameter, the current module, then imports.
The profile chooses the intrinsic fallback and the meaning of type sugar.  Qualified names traverse only namespace paths bound by imports and
public module re-exports.
-/

set_option autoImplicit false

namespace Solcore.Frontend

/-- The declaration-local information needed to resolve source types. -/
structure ProgramTypeScope where
  currentModule : Workspace.ModuleId
  genericOwner : Resolved.DeclarationId
  genericParameters : List String
  deriving Repr

namespace ProgramTypeScope

/-- Resolve types in the scope introduced by one cataloged declaration, and then
by a method's own type parameters (`names`), which follow its declaration's; with
none, the scope is the declaration's. -/
def ofDeclaration (declaration : ProgramDeclaration) (names : List String := []) :
    ProgramTypeScope := {
  currentModule := declaration.id.moduleId
  genericOwner := declaration.id
  genericParameters := match names with
    | [] => declaration.genericParameters
    | names => declaration.genericParameters ++ names
}

/-- The scope, and then a method's own type parameters (`names`); with none, the
scope itself. -/
def withNames (scope : ProgramTypeScope) (names : List String) : ProgramTypeScope :=
  { scope with genericParameters := match names with
    | [] => scope.genericParameters
    | names => scope.genericParameters ++ names }

end ProgramTypeScope

/-- Ordinary source-type resolution failures. -/
inductive ProgramTypeResolutionError where
  | duplicateGenericParameter
      (name : String) (firstIndex duplicateIndex : Nat)
  | unknownTypeName (components : List String)
  | ambiguousTypeName
      (components : List String) (candidates : List Resolved.DeclarationId)
  | typeParameterApplied
      (name : String) (parameterIndex argumentCount : Nat)
  | typeArityMismatch
      (components : List String) (expected actual : Nat)
  | importVisibility (errors : List ProgramImportError)
  | cyclicTypeAlias (cycle : List Resolved.DeclarationId)
  | aliasExpansionLimit
  | nestingLimit
  /-- A memory array whose element is not `word`, one of the twelve types or a
  memory array, as `TypeSystem.Ty.arrayElementAllowed` admits, a slice whose
  base is not a memory array or a slice, a memref whose element no memory array
  holds, or a mapping that holds any of them. -/
  | unsupportedArrayType (type : TypeSystem.Ty)
  deriving Repr, DecidableEq

/-- Exact source spelling components, with all occurrence spans erased. -/
def programTypeNameComponents (name : Syntax.QualifiedName) : List String :=
  name.value.components.toList.map (·.value)

private def findNameIndex? (needle : String) : List String → Nat → Option Nat
  | [], _ => none
  | name :: rest, index =>
      if name = needle then some index else findNameIndex? needle rest (index + 1)

private def duplicateGenericParameterAux?
    (seen : List (String × Nat)) : List String → Nat →
      Option ProgramTypeResolutionError
  | [], _ => none
  | name :: rest, index =>
      match seen.find? fun previous => previous.1 == name with
      | some previous => some (.duplicateGenericParameter name previous.2 index)
      | none => duplicateGenericParameterAux? ((name, index) :: seen) rest (index + 1)

/-- Reject an ambiguous generic binder list before resolving any occurrence. -/
def validateProgramTypeScope
    (scope : ProgramTypeScope) : Except ProgramTypeResolutionError Unit :=
  match duplicateGenericParameterAux? [] scope.genericParameters 0 with
  | none => .ok ()
  | some error => .error error

/-- Lean treats `bool` and `word` as builtins in both profiles. Its compiler profile also treats
the twelve fixed-width integer types as builtins. The Rust compiler finds their declarations
in std. `()` is the empty tuple type. Without a declaration or import, `Bool`, `Word`, `Unit` and
`unit` are undefined (`SC0103`). -/
private def builtinTypeName? (profile : SourceProfile) : String → Option TypeSystem.BuiltinType
  | "bool" => some .bool
  | "word" => some .word
  | name => if profile == .compiler then (TypeSystem.FixedInteger.ofName? name).map .fixed else none

private def declaredType (profile : SourceProfile)
    (components : List String) (declaration : ProgramDeclaration)
    (arguments : List TypeSystem.Ty) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  if declaration.genericParameters.length = arguments.length then
    .ok (if profile == .fullSource && SourceTypeItem.string.isDeclaration declaration then
      TypeSystem.Ty.string else TypeSystem.Ty.nominal declaration.id arguments)
  else
    .error (.typeArityMismatch components
      declaration.genericParameters.length arguments.length)

private def uniqueDeclaredType (profile : SourceProfile)
    (components : List String) (arguments : List TypeSystem.Ty) :
    List ProgramDeclaration → Except ProgramTypeResolutionError TypeSystem.Ty
  | [] => .error (.unknownTypeName components)
  | [declaration] => declaredType profile components declaration arguments
  | declarations =>
      .error (.ambiguousTypeName components (declarations.map (·.id)))

/-- Resolve the staged integer intrinsic, or std's slice type `arraySlice<B>` or
element reference `memref<T>`, after the caller has exhausted every user-defined
type visible at the current lookup boundary. -/
private def resolveBuiltinFallback (profile : SourceProfile)
    (components : List String) (name : String)
    (arguments : List TypeSystem.Ty) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  if name = "integer" then
    if arguments.isEmpty then
      .ok TypeSystem.Ty.integer
    else
      .error (.typeArityMismatch components 0 arguments.length)
  else if profile = .compiler ∧ name = "arraySlice" then
    match arguments with
    | [base] => .ok (TypeSystem.Ty.arraySlice base)
    | _ => .error (.typeArityMismatch components 1 arguments.length)
  else if profile = .compiler ∧ name = "memref" then
    match arguments with
    | [element] => .ok (TypeSystem.Ty.memref element)
    | _ => .error (.typeArityMismatch components 1 arguments.length)
  else
    .error (.unknownTypeName components)

/-- Only a contract overlay has more binders than the written type.
They occupy the same initial positions in every member and local declaration. -/
private def enclosingArity (d : ProgramDeclaration) : Nat :=
  match d.source.value with
  | .enum e => d.genericParameters.length -
      (e.value.parameters.map (·.elements.toList.length)).getD 0
  | .typeAlias a => d.genericParameters.length -
      (a.value.parameters.map (·.elements.length)).getD 0
  | _ => 0

private def localTypeArguments (scope : ProgramTypeScope) (ds : List ProgramDeclaration)
    (args : List TypeSystem.Ty) : List TypeSystem.Ty :=
  match ds with
  | [d] => (List.range (enclosingArity d)).map (fun i =>
      TypeSystem.Ty.parameter ⟨scope.genericOwner, i⟩) ++ args
  | _ => args

private def resolveNamedProgramType
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (components : List String) (arguments : List TypeSystem.Ty) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  match components with
  | [] => .error (.unknownTypeName [])
  | [name] =>
      match findNameIndex? name scope.genericParameters 0 with
      | some index =>
          if arguments.isEmpty then
            .ok (.parameter { owner := scope.genericOwner, index })
          else
            .error (.typeParameterApplied name index arguments.length)
      | none =>
          -- The Rust compiler's `lookup_type` checks local types, imports, then builtins. A program
          -- can declare its own `word` or `Word`.
          match environment.localTypesNamed scope.currentModule name with
          | [] =>
              match buildProgramImports environment scope.currentModule with
              | .error errors => .error (.importVisibility errors)
              | .ok visibility =>
                  match visibility.typesNamed name with
                  | [] =>
                      match builtinTypeName? environment.profile name with
                      | some builtin =>
                          if arguments.isEmpty then
                            .ok (.constructor (.builtin builtin))
                          else
                            .error (.typeArityMismatch components 0 arguments.length)
                      | none =>
                          match environment.builtinTypesNamed name with
                          | [] => resolveBuiltinFallback environment.profile components name arguments
                          | builtin => uniqueDeclaredType environment.profile components arguments builtin
                  | importedCandidates =>
                      uniqueDeclaredType environment.profile components arguments importedCandidates
          | localCandidates =>
              uniqueDeclaredType environment.profile components
                (localTypeArguments scope localCandidates arguments) localCandidates
  | _ =>
      let name := components.getLast!
      let moduleComponents := components.dropLast
      match buildProgramImports environment scope.currentModule with
      | .error errors => .error (.importVisibility errors)
      | .ok visibility =>
          if visibility.hasNamespaceRoot moduleComponents then
            uniqueDeclaredType environment.profile components arguments
              (visibility.typesInNamespacePathNamed moduleComponents name)
          else
            .error (.unknownTypeName components)

private def tupleProgramType : List TypeSystem.Ty → TypeSystem.Ty
  | [] => .constructor (.builtin .unit)
  | [type] => type
  | type :: rest => .product type (tupleProgramType rest)

mutual

  private def resolveProgramTypeExprFuel
      (environment : ProgramEnvironment) (scope : ProgramTypeScope) :
      Nat → Syntax.TypeExpr → Except ProgramTypeResolutionError TypeSystem.Ty
    | 0, _ => .error .nestingLimit
    | fuel + 1, ⟨_, .named name arguments⟩ => do
        let resolvedArguments ←
          match arguments with
          | none => pure []
          | some values =>
              resolveProgramTypeExprListFuel environment scope fuel
                values.elements.toList
        resolveNamedProgramType environment scope
          (programTypeNameComponents name) resolvedArguments
    | fuel + 1, ⟨_, .mapping _ _ key value⟩ => do
        let resolvedKey ← resolveProgramTypeExprFuel environment scope fuel key
        let resolvedValue ← resolveProgramTypeExprFuel environment scope fuel value
        match environment.profile with
        | .compiler => pure (.mapping resolvedKey resolvedValue)
        | .fullSource => resolveNamedProgramType environment scope ["mapping"] [resolvedKey, resolvedValue]
    | fuel + 1, ⟨_, .proxy _ inner⟩ => do
        let resolved ← resolveProgramTypeExprFuel environment scope fuel inner
        match environment.profile with
        | .compiler => pure (.proxy resolved)
        | .fullSource => resolveNamedProgramType environment scope ["Proxy"] [resolved]
    | fuel + 1, ⟨_, .function _ parameters returns⟩ => do
        let resolvedParameters ←
          resolveProgramTypeExprListFuel environment scope fuel parameters.elements
        let resolvedReturns ←
          match returns with
          | none => pure []
          | some values =>
              resolveProgramTypeExprListFuel environment scope fuel values.elements
        pure (.function (tupleProgramType resolvedParameters)
          (tupleProgramType resolvedReturns))
    | fuel + 1, ⟨_, .comptime _ _ inner⟩ => do
        let resolved ← resolveProgramTypeExprFuel environment scope fuel inner
        pure (.comptime resolved)
    | fuel + 1, ⟨_, .tuple elements⟩ => do
        let resolved ← resolveProgramTypeExprListFuel environment scope fuel elements
        pure (tupleProgramType resolved)
    | fuel + 1, ⟨_, .array element _⟩ => do
        let resolved ← resolveProgramTypeExprFuel environment scope fuel element
        pure (TypeSystem.Ty.array resolved)
    | _ + 1, ⟨_, .error⟩ => pure .error

  private def resolveProgramTypeExprListFuel
      (environment : ProgramEnvironment) (scope : ProgramTypeScope) :
      Nat → List Syntax.TypeExpr →
        Except ProgramTypeResolutionError (List TypeSystem.Ty)
    | _, [] => pure []
    | 0, _ :: _ => .error .nestingLimit
    | fuel + 1, source :: rest => do
        let type ← resolveProgramTypeExprFuel environment scope fuel source
        let types ← resolveProgramTypeExprListFuel environment scope fuel rest
        pure (type :: types)

end

private def locateType (env : ProgramEnvironment) (t : TypeSystem.Ty)
    (loc : SourceArrayTypes.Location := .value) : Except ProgramTypeResolutionError TypeSystem.Ty := do
  let r ← (SourceArrayTypes.resolve env loc t).mapError (fun name => .unknownTypeName [name])
  return r.val

private def resolveLocatedType (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (fuel : Nat) (source : Syntax.TypeExpr) (loc : SourceArrayTypes.Location := .value) :=
  (resolveProgramTypeExprFuel env scope fuel source).bind (locateType env · loc)

private def resolveLocatedTypes (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (fuel : Nat) (sources : List Syntax.TypeExpr) :=
  (resolveProgramTypeExprListFuel env scope fuel sources).bind (List.mapM (locateType env ·))

/-! Type aliases are first cataloged as declaration-headed types by the
structural resolver above.  Normalization is a separate pass so that an alias
body can be resolved in the scope of its declaration rather than the scope of
the use which selected it. -/

private structure ProgramTypeAliasApplication where
  declaration : ProgramDeclaration
  body : Syntax.TypeExpr
  arguments : List TypeSystem.Ty

private def programTypeApplicationSpine :
    TypeSystem.Ty → TypeSystem.Ty × List TypeSystem.Ty
  | .application function argument =>
      let (head, arguments) := programTypeApplicationSpine function
      (head, arguments ++ [argument])
  | type => (type, [])

private def programTypeAliasApplication?
    (environment : ProgramEnvironment) (type : TypeSystem.Ty) :
    Option ProgramTypeAliasApplication :=
  let (head, arguments) := programTypeApplicationSpine type
  match head with
  | .constructor (.declaration id) => do
      let declaration ← environment.declaration? id
      match declaration.kind, declaration.source.value with
      | .typeAlias, .typeAlias alias => some {
          declaration
          body := alias.value.value
          arguments
        }
      | _, _ => none
  | _ => none

private def programTypeAliasParameters
    (declaration : ProgramDeclaration) :
    List TypeSystem.TypeParameterId :=
  declaration.genericParameters.zipIdx.map fun (_, index) =>
    { owner := declaration.id, index }

private def programTypeAliasNameComponents
    (declaration : ProgramDeclaration) : List String :=
  match declaration.name with
  | some name => [name]
  | none => []

private def programTypeAliasCycle
    (stack : List Resolved.DeclarationId) (repeated : Resolved.DeclarationId) :
    List Resolved.DeclarationId :=
  let cycle := stack.dropWhile fun declaration =>
    decide (declaration ≠ repeated)
  cycle ++ [repeated]

private abbrev ProgramTypeAliasNormalizationM (α : Type) :=
  StateT Nat (Except ProgramTypeResolutionError) α

/-- Consume one shared alias-normalization node.  The state is threaded across
siblings so branching aliases cannot multiply work outside the total budget. -/
private def consumeProgramTypeAliasNode :
    ProgramTypeAliasNormalizationM Unit := do
  match ← get with
  | 0 => throw .aliasExpansionLimit
  | remaining + 1 => set remaining

mutual

  private def normalizeProgramTypeAliasesFuel
      (environment : ProgramEnvironment) :
      Nat → Nat → List Resolved.DeclarationId → TypeSystem.Ty →
        ProgramTypeAliasNormalizationM TypeSystem.Ty
    | 0, _, _, _ => throw .nestingLimit
    | structuralFuel + 1, aliasDepth, stack, type => do
        consumeProgramTypeAliasNode
        let structuralBudget := structuralFuel + 1
        match programTypeAliasApplication? environment type with
        | some application =>
            match aliasDepth with
            | 0 => throw .aliasExpansionLimit
            | remainingAliasDepth + 1 => do
                let declaration := application.declaration
                if stack.any fun active => decide (active = declaration.id) then
                  throw (.cyclicTypeAlias
                    (programTypeAliasCycle stack declaration.id))
                if declaration.genericParameters.length !=
                    application.arguments.length then
                  throw (.typeArityMismatch
                    (programTypeAliasNameComponents declaration)
                    declaration.genericParameters.length
                    application.arguments.length)
                let arguments ← normalizeProgramTypeAliasListFuel environment
                  structuralFuel (remainingAliasDepth + 1) stack
                    application.arguments
                let aliasScope := ProgramTypeScope.ofDeclaration declaration
                validateProgramTypeScope aliasScope
                let rawBody ← resolveLocatedType environment
                  aliasScope structuralBudget application.body
                let substitution : TypeSystem.ParameterSubstitution :=
                  (programTypeAliasParameters declaration).zip arguments
                normalizeProgramTypeAliasesFuel environment structuralBudget
                  remainingAliasDepth (stack ++ [declaration.id])
                  (substitution.apply rawBody)
        | none =>
            match type with
            | .application function argument => do
                let normalizedFunction ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack function
                let normalizedArgument ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack argument
                pure (.application normalizedFunction normalizedArgument)
            | .function parameter result => do
                let normalizedParameter ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack parameter
                let normalizedResult ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack result
                pure (.function normalizedParameter normalizedResult)
            | .product left right => do
                let normalizedLeft ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack left
                let normalizedRight ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack right
                pure (.product normalizedLeft normalizedRight)
            | .mapping key value => do
                let normalizedKey ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack key
                let normalizedValue ← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack value
                pure (.mapping normalizedKey normalizedValue)
            | .proxy inner =>
                return .proxy (← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack inner)
            | .comptime inner =>
                return .comptime (← normalizeProgramTypeAliasesFuel environment
                  structuralFuel aliasDepth stack inner)
            | .variable _
            | .parameter _
            | .constructor _
            | .error => pure type
  termination_by structuralFuel aliasDepth _ type =>
    (structuralFuel + aliasDepth, sizeOf type)
  decreasing_by all_goals omega

  private def normalizeProgramTypeAliasListFuel
      (environment : ProgramEnvironment) :
      Nat → Nat → List Resolved.DeclarationId → List TypeSystem.Ty →
        ProgramTypeAliasNormalizationM (List TypeSystem.Ty)
    | _, _, _, [] => pure []
    | 0, _, _, _ :: _ => throw .nestingLimit
    | structuralFuel + 1, aliasDepth, stack, type :: rest => do
        let normalized ← normalizeProgramTypeAliasesFuel environment
          structuralFuel aliasDepth stack type
        let normalizedRest ← normalizeProgramTypeAliasListFuel environment
          (structuralFuel + 1) aliasDepth stack rest
        pure (normalized :: normalizedRest)
  termination_by structuralFuel aliasDepth _ types =>
    (structuralFuel + aliasDepth, sizeOf types)

end

private def runProgramTypeAliasNormalization
    {α : Type} (nodeBudget : Nat)
    (computation : ProgramTypeAliasNormalizationM α) :
    Except ProgramTypeResolutionError α := do
  let result ← computation.run nodeBudget
  pure result.1

/-- The memory arrays of a normalized type are well formed, as
`TypeSystem.Ty.arraysWellFormed` checks once every alias is expanded. -/
private def checkProgramTypeArrays (type : TypeSystem.Ty) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  if type.arraysWellFormed then pure type else .error (.unsupportedArrayType type)

/-- The memory arrays of every normalized type in a list are well formed. -/
private def checkProgramTypeArrayList (types : List TypeSystem.Ty) :
    Except ProgramTypeResolutionError (List TypeSystem.Ty) :=
  match types.find? (fun type => !type.arraysWellFormed) with
  | some type => .error (.unsupportedArrayType type)
  | none => pure types

/-- Default structural-resolution budget; extreme generated trees can opt in
to a larger explicit budget through `resolveProgramTypeExprWithFuel`. -/
def defaultProgramTypeResolutionFuel : Nat := 4096

/-- Default total node budget for transparent-alias normalization.  The same
value also bounds a single alias chain for executable termination. -/
def defaultProgramTypeAliasExpansionFuel : Nat := 16384

/-- Resolve and transparently expand one source type with independent
structural and alias-expansion budgets. -/
def resolveProgramTypeExprWithBudgets
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (structuralFuel aliasExpansionFuel : Nat) (source : Syntax.TypeExpr) :
    Except ProgramTypeResolutionError TypeSystem.Ty := do
  validateProgramTypeScope scope
  let raw ← resolveLocatedType environment scope structuralFuel source
  let normalized ← runProgramTypeAliasNormalization aliasExpansionFuel
    (normalizeProgramTypeAliasesFuel environment structuralFuel
      aliasExpansionFuel [] raw)
  checkProgramTypeArrays normalized

/-- Check one field with the remaining normalization budget of its constructor.
A successful expansion leaves the unused nodes for the following fields. -/
def resolveConstructorField (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (source : Syntax.TypeExpr) (nodes : Nat) :
    Except ProgramTypeResolutionError (TypeSystem.Ty × Nat) := do
  validateProgramTypeScope scope
  let raw ← resolveLocatedType environment scope defaultProgramTypeResolutionFuel source
  let (ty, left) ← (normalizeProgramTypeAliasesFuel environment defaultProgramTypeResolutionFuel
    defaultProgramTypeAliasExpansionFuel [] raw).run nodes
  return (← checkProgramTypeArrays ty, left)

/-- On a failed expansion, find the outermost alias whose body consumed
the last node. Arguments normalize before the alias is active. A previous
sibling can spend part of the budget without being the source of the error. -/
private def expansionOwner? (env : ProgramEnvironment) :
    Nat → Nat → Nat → TypeSystem.Ty → Option ProgramDeclaration
  | 0, _, _, _ | _, 0, _, _ | _, _, 0, _ => none
  | depth + 1, structural + 1, nodes + 1, ty => Id.run do
    let app := programTypeAliasApplication? env ty
    let children := match app with
      | some a => a.arguments
      | none => match ty with
        | .application a b | .product a b | .function a b | .mapping a b => [a, b]
        | .proxy a | .comptime a => [a]
        | _ => []
    let childFuel := if app.isSome then structural - 1 else structural
    let mut left := nodes
    for child in children do
      match (normalizeProgramTypeAliasesFuel env childFuel
          defaultProgramTypeAliasExpansionFuel [] child).run left with
      | .ok (_, remaining) => left := remaining
      | .error .aliasExpansionLimit => return expansionOwner? env depth childFuel left child
      | .error _ => return none
    return app.map (·.declaration)

/-- Replay the failing field only, at the same remaining constructor budget. -/
def constructorFieldExpansionOwner? (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (source : Syntax.TypeExpr) (nodes : Nat) : Option ProgramDeclaration := do
  let raw ← (resolveLocatedType env scope defaultProgramTypeResolutionFuel source).toOption
  expansionOwner? env defaultProgramTypeResolutionFuel defaultProgramTypeResolutionFuel nodes raw

/-- Bracket syntax in a contract field starts in the storage location. -/
def resolveProgramStorageTypeExpr (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (source : Syntax.TypeExpr) : Except ProgramTypeResolutionError TypeSystem.Ty := do
  validateProgramTypeScope scope
  let raw ← resolveLocatedType environment scope defaultProgramTypeResolutionFuel source .storageTag
  let normalized ← runProgramTypeAliasNormalization defaultProgramTypeAliasExpansionFuel
    (normalizeProgramTypeAliasesFuel environment defaultProgramTypeResolutionFuel
      defaultProgramTypeAliasExpansionFuel [] raw)
  checkProgramTypeArrays normalized

/-- Resolve and transparently expand a source-ordered list with independent
structural and alias-expansion budgets. -/
def resolveProgramTypeExprListWithBudgets
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (structuralFuel aliasExpansionFuel : Nat) (sources : List Syntax.TypeExpr) :
    Except ProgramTypeResolutionError (List TypeSystem.Ty) := do
  validateProgramTypeScope scope
  let raw ← resolveLocatedTypes environment scope structuralFuel sources
  let normalized ← runProgramTypeAliasNormalization aliasExpansionFuel
    (normalizeProgramTypeAliasListFuel environment structuralFuel
      aliasExpansionFuel [] raw)
  checkProgramTypeArrayList normalized

/-- Resolve and normalize one alias declaration body while treating the
declaration itself as the root of cycle diagnostics. -/
def resolveProgramTypeAliasBodyWithBudgets
    (environment : ProgramEnvironment) (declaration : ProgramDeclaration)
    (structuralFuel aliasExpansionFuel : Nat) (source : Syntax.TypeExpr) :
    Except ProgramTypeResolutionError TypeSystem.Ty := do
  let scope := ProgramTypeScope.ofDeclaration declaration
  validateProgramTypeScope scope
  let raw ← resolveLocatedType environment scope structuralFuel source
  let normalized ← runProgramTypeAliasNormalization aliasExpansionFuel
    (normalizeProgramTypeAliasesFuel environment structuralFuel
      aliasExpansionFuel [declaration.id] raw)
  checkProgramTypeArrays normalized

/-- Resolve every name occurrence with an explicit structural budget. -/
def resolveProgramTypeExprWithFuel
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (fuel : Nat) (source : Syntax.TypeExpr) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  resolveProgramTypeExprWithBudgets environment scope fuel
    defaultProgramTypeAliasExpansionFuel source

/-- Resolve a source-ordered list with an explicit structural budget. -/
def resolveProgramTypeExprListWithFuel
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (fuel : Nat) (sources : List Syntax.TypeExpr) :
    Except ProgramTypeResolutionError (List TypeSystem.Ty) :=
  resolveProgramTypeExprListWithBudgets environment scope fuel
    defaultProgramTypeAliasExpansionFuel sources

/-- Resolve one alias declaration body with declaration-rooted cycle paths. -/
def resolveProgramTypeAliasBody
    (environment : ProgramEnvironment) (declaration : ProgramDeclaration)
    (source : Syntax.TypeExpr) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  resolveProgramTypeAliasBodyWithBudgets environment declaration
    defaultProgramTypeResolutionFuel defaultProgramTypeAliasExpansionFuel source

/-- Resolve every name occurrence in one canonical source type expression. -/
def resolveProgramTypeExpr
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (source : Syntax.TypeExpr) :
    Except ProgramTypeResolutionError TypeSystem.Ty :=
  resolveProgramTypeExprWithFuel environment scope
    defaultProgramTypeResolutionFuel source

/-- Resolve a source-ordered list of type expressions. -/
def resolveProgramTypeExprList
    (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (sources : List Syntax.TypeExpr) :
    Except ProgramTypeResolutionError (List TypeSystem.Ty) :=
  resolveProgramTypeExprListWithFuel environment scope
    defaultProgramTypeResolutionFuel sources

/-! Successful source-type resolution cannot manufacture flexible inference
metavariables.  This is the algorithmic closedness premise needed before a
resolved type can be related to the declaration-owned binders and nominal
catalogs of `SourceSemantics.TypeWellScoped`. -/

private def ProgramTypesVariablesBelow
    (next : Nat) (types : List TypeSystem.Ty) : Prop :=
  ∀ type ∈ types, type.VariablesBelow next

private theorem programTypesVariablesBelow_nil (next : Nat) :
    ProgramTypesVariablesBelow next [] := by
  simp [ProgramTypesVariablesBelow]

private theorem programTypesVariablesBelow_cons
    {next : Nat} {head : TypeSystem.Ty} {tail : List TypeSystem.Ty}
    (headBelow : head.VariablesBelow next)
    (tailBelow : ProgramTypesVariablesBelow next tail) :
    ProgramTypesVariablesBelow next (head :: tail) := by
  simpa [ProgramTypesVariablesBelow] using ⟨headBelow, tailBelow⟩

private theorem applyMany_variablesBelow
    {next : Nat} {head : TypeSystem.Ty} {arguments : List TypeSystem.Ty}
    (headBelow : head.VariablesBelow next)
    (argumentsBelow : ProgramTypesVariablesBelow next arguments) :
    (TypeSystem.Ty.applyMany head arguments).VariablesBelow next := by
  induction arguments generalizing head with
  | nil => simpa [TypeSystem.Ty.applyMany] using headBelow
  | cons argument arguments induction =>
      apply induction
      · simp only [TypeSystem.Ty.variablesBelow_application_iff]
        exact ⟨headBelow, argumentsBelow argument (by simp)⟩
      · intro type member
        exact argumentsBelow type (by simp [member])

private theorem nominal_variablesBelow
    {next : Nat} {declaration : Resolved.DeclarationId}
    {arguments : List TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments) :
    (TypeSystem.Ty.nominal declaration arguments).VariablesBelow next := by
  apply applyMany_variablesBelow
  · simp
  · exact argumentsBelow

private theorem tupleProgramType_variablesBelow
    {next : Nat} {types : List TypeSystem.Ty}
    (typesBelow : ProgramTypesVariablesBelow next types) :
    (tupleProgramType types).VariablesBelow next := by
  induction types with
  | nil => simp [tupleProgramType]
  | cons head tail induction =>
      cases tail with
      | nil => exact typesBelow head (by simp)
      | cons nextHead rest =>
          simp only [tupleProgramType,
            TypeSystem.Ty.variablesBelow_product_iff]
          exact ⟨typesBelow head (by simp), induction (by
            intro type member
            exact typesBelow type (by simp [member]))⟩

private theorem parameterSubstitution_lookup_mem
    {substitution : TypeSystem.ParameterSubstitution}
    {parameter : TypeSystem.TypeParameterId} {replacement : TypeSystem.Ty}
    (found : substitution.lookup? parameter = some replacement) :
    (parameter, replacement) ∈ substitution := by
  induction substitution with
  | nil => simp [TypeSystem.ParameterSubstitution.lookup?] at found
  | cons entry rest induction =>
      rcases entry with ⟨candidate, candidateReplacement⟩
      by_cases same : candidate = parameter
      · subst candidate
        simp [TypeSystem.ParameterSubstitution.lookup?] at found
        cases found
        simp
      · have tailFound :
            TypeSystem.ParameterSubstitution.lookup? rest parameter =
              some replacement := by
          simpa [TypeSystem.ParameterSubstitution.lookup?, same] using found
        exact List.mem_cons_of_mem _ (induction tailFound)

private theorem parameterSubstitution_variablesBelow
    {next : Nat} {substitution : TypeSystem.ParameterSubstitution}
    {type : TypeSystem.Ty}
    (rangesBelow : ProgramTypesVariablesBelow next (substitution.map Prod.snd))
    (typeBelow : type.VariablesBelow next) :
    (substitution.apply type).VariablesBelow next := by
  induction type with
  | «variable» metavariable =>
      simpa [TypeSystem.ParameterSubstitution.apply] using typeBelow
  | parameter candidate =>
      cases found : substitution.lookup? candidate with
      | none => simp [TypeSystem.ParameterSubstitution.apply, found]
      | some replacement =>
          simp only [TypeSystem.ParameterSubstitution.apply, found,
            Option.getD_some]
          exact rangesBelow replacement (List.mem_map.mpr
            ⟨(candidate, replacement), parameterSubstitution_lookup_mem found,
              rfl⟩)
  | constructor constructor => simp [TypeSystem.ParameterSubstitution.apply]
  | application left right leftInduction rightInduction =>
      have parts := (TypeSystem.Ty.variablesBelow_application_iff
        next left right).mp typeBelow
      simp only [TypeSystem.ParameterSubstitution.apply,
        TypeSystem.Ty.variablesBelow_application_iff]
      exact ⟨leftInduction parts.1, rightInduction parts.2⟩
  | function parameter result parameterInduction resultInduction =>
      have parts := (TypeSystem.Ty.variablesBelow_function_iff
        next parameter result).mp typeBelow
      simp only [TypeSystem.ParameterSubstitution.apply,
        TypeSystem.Ty.variablesBelow_function_iff]
      exact ⟨parameterInduction parts.1, resultInduction parts.2⟩
  | product left right leftInduction rightInduction =>
      have parts := (TypeSystem.Ty.variablesBelow_product_iff
        next left right).mp typeBelow
      simp only [TypeSystem.ParameterSubstitution.apply,
        TypeSystem.Ty.variablesBelow_product_iff]
      exact ⟨leftInduction parts.1, rightInduction parts.2⟩
  | mapping key value keyInduction valueInduction =>
      have parts := (TypeSystem.Ty.variablesBelow_mapping_iff
        next key value).mp typeBelow
      simp only [TypeSystem.ParameterSubstitution.apply,
        TypeSystem.Ty.variablesBelow_mapping_iff]
      exact ⟨keyInduction parts.1, valueInduction parts.2⟩
  | proxy inner induction =>
      simpa [TypeSystem.ParameterSubstitution.apply] using induction typeBelow
  | comptime inner induction =>
      simpa [TypeSystem.ParameterSubstitution.apply] using induction typeBelow
  | error => simp [TypeSystem.ParameterSubstitution.apply]

private theorem declaredType_variablesBelow
    {profile : SourceProfile} {next : Nat} {components : List String}
    {declaration : ProgramDeclaration} {arguments : List TypeSystem.Ty}
    {resolved : TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments)
    (success : declaredType profile components declaration arguments = .ok resolved) :
    resolved.VariablesBelow next := by
  simp only [declaredType] at success
  split at success
  · injection success with resolvedEq
    subst resolved
    split
    · exact TypeSystem.Ty.variablesBelow_constructor next _
    · exact nominal_variablesBelow argumentsBelow
  · simp at success

private theorem uniqueDeclaredType_variablesBelow
    {profile : SourceProfile} {next : Nat} {components : List String} {arguments : List TypeSystem.Ty}
    {declarations : List ProgramDeclaration} {resolved : TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments)
    (success : uniqueDeclaredType profile components arguments declarations =
      .ok resolved) :
    resolved.VariablesBelow next := by
  cases declarations with
  | nil => simp [uniqueDeclaredType] at success
  | cons declaration rest =>
      cases rest with
      | nil =>
          exact declaredType_variablesBelow argumentsBelow
            (by simpa [uniqueDeclaredType] using success)
      | cons nextDeclaration tail =>
          simp [uniqueDeclaredType] at success

private theorem resolveBuiltinFallback_variablesBelow
    {profile : SourceProfile} {next : Nat} {components : List String} {name : String}
    {arguments : List TypeSystem.Ty} {resolved : TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments)
    (success : resolveBuiltinFallback profile components name arguments =
      .ok resolved) :
    resolved.VariablesBelow next := by
  simp only [resolveBuiltinFallback] at success
  split at success
  · split at success
    · injection success with resolvedEq
      subst resolved
      exact TypeSystem.Ty.variablesBelow_constructor next
        (.builtin .integer)
    · simp at success
  · split at success
    · match arguments, argumentsBelow, success with
      | [base], argumentsBelow, success =>
          injection success with resolvedEq
          subst resolved
          simpa [TypeSystem.Ty.arraySlice] using argumentsBelow base (by simp)
      | [], _, success => simp at success
      | _ :: _ :: _, _, success => simp at success
    · split at success
      · match arguments, argumentsBelow, success with
        | [element], argumentsBelow, success =>
            injection success with resolvedEq
            subst resolved
            simpa [TypeSystem.Ty.memref] using argumentsBelow element (by simp)
        | [], _, success => simp at success
        | _ :: _ :: _, _, success => simp at success
      · simp at success

private theorem localTypeArguments_variablesBelow
    {next : Nat} {arguments : List TypeSystem.Ty}
    (scope : ProgramTypeScope) (ds : List ProgramDeclaration)
    (h : ProgramTypesVariablesBelow next arguments) :
    ProgramTypesVariablesBelow next (localTypeArguments scope ds arguments) := by
  unfold localTypeArguments
  split
  · intro t ht
    rcases List.mem_append.mp ht with left | right
    · rcases List.mem_map.mp left with ⟨i, _, rfl⟩
      simp
    · exact h t right
  · exact h

private theorem resolveNamedProgramType_variablesBelow
    {next : Nat} {environment : ProgramEnvironment}
    {scope : ProgramTypeScope} {components : List String}
    {arguments : List TypeSystem.Ty} {resolved : TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments)
    (success : resolveNamedProgramType environment scope components arguments =
      .ok resolved) :
    resolved.VariablesBelow next := by
  cases components with
  | nil => simp [resolveNamedProgramType] at success
  | cons first rest =>
      cases rest with
      | nil =>
          simp only [resolveNamedProgramType] at success
          split at success
          · split at success
            · injection success with resolvedEq
              subst resolved
              simp
            · simp at success
          · split at success
            · split at success
              · simp at success
              · split at success
                · split at success
                  · split at success
                    · injection success with resolvedEq
                      subst resolved
                      simp
                    · simp at success
                  · split at success
                    · exact resolveBuiltinFallback_variablesBelow argumentsBelow success
                    · exact uniqueDeclaredType_variablesBelow argumentsBelow success
                · exact uniqueDeclaredType_variablesBelow argumentsBelow success
            · exact uniqueDeclaredType_variablesBelow
                (localTypeArguments_variablesBelow scope _ argumentsBelow) success
      | cons second tail =>
          simp only [resolveNamedProgramType] at success
          split at success
          · simp at success
          · split at success
            · exact uniqueDeclaredType_variablesBelow argumentsBelow success
            · simp at success

private theorem resolveProgramTypeFuel_variablesBelow
    (next : Nat) (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (fuel : Nat) :
    (∀ source resolved,
      resolveProgramTypeExprFuel environment scope fuel source = .ok resolved →
        resolved.VariablesBelow next) ∧
    (∀ sources resolved,
      resolveProgramTypeExprListFuel environment scope fuel sources =
          .ok resolved →
        ProgramTypesVariablesBelow next resolved) := by
  induction fuel with
  | zero =>
      constructor
      · intro source resolved success
        simp [resolveProgramTypeExprFuel] at success
      · intro sources resolved success
        cases sources with
        | nil =>
            simp [resolveProgramTypeExprListFuel, pure, Pure.pure,
              Except.pure] at success
            subst resolved
            exact programTypesVariablesBelow_nil next
        | cons source rest =>
            simp [resolveProgramTypeExprListFuel] at success
  | succ fuel induction =>
      rcases induction with ⟨resolveInduction, listInduction⟩
      constructor
      · intro source resolved success
        rcases source with ⟨span, source⟩
        cases source with
        | named name arguments =>
            cases arguments with
            | none =>
                exact resolveNamedProgramType_variablesBelow
                  (programTypesVariablesBelow_nil next)
                  (by simpa [resolveProgramTypeExprFuel] using success)
            | some arguments =>
                cases argumentsResult : resolveProgramTypeExprListFuel
                    environment scope fuel arguments.elements.toList with
                | error error =>
                    simp [resolveProgramTypeExprFuel, argumentsResult, bind,
                      Except.bind] at success
                | ok resolvedArguments =>
                    apply resolveNamedProgramType_variablesBelow
                      (listInduction _ _ argumentsResult)
                    simpa [resolveProgramTypeExprFuel, argumentsResult, bind,
                      Except.bind] using success
        | mapping keyword argumentsSpan key value =>
            cases keyResult : resolveProgramTypeExprFuel environment scope fuel key with
            | error error =>
                simp [resolveProgramTypeExprFuel, keyResult, bind,
                  Except.bind] at success
            | ok resolvedKey =>
                cases valueResult : resolveProgramTypeExprFuel environment scope fuel value with
                | error error =>
                    simp [resolveProgramTypeExprFuel, keyResult, valueResult,
                      bind, Except.bind] at success
                | ok resolvedValue =>
                    have hk := resolveInduction _ _ keyResult
                    have hv := resolveInduction _ _ valueResult
                    cases profile : environment.profile with
                    | compiler =>
                        simp [resolveProgramTypeExprFuel, keyResult, valueResult, profile,
                          bind, Except.bind, pure, Pure.pure, Except.pure] at success
                        subst resolved
                        exact (TypeSystem.Ty.variablesBelow_mapping_iff ..).mpr ⟨hk, hv⟩
                    | fullSource =>
                        apply resolveNamedProgramType_variablesBelow
                          (programTypesVariablesBelow_cons hk
                            (programTypesVariablesBelow_cons hv (programTypesVariablesBelow_nil next)))
                        simpa [resolveProgramTypeExprFuel, keyResult, valueResult, profile,
                          bind, Except.bind] using success
        | proxy marker inner =>
            cases innerResult : resolveProgramTypeExprFuel environment scope fuel inner with
            | error error =>
                simp [resolveProgramTypeExprFuel, innerResult, bind,
                  Except.bind] at success
            | ok resolvedInner =>
                have hi := resolveInduction _ _ innerResult
                cases profile : environment.profile with
                | compiler =>
                    simp [resolveProgramTypeExprFuel, innerResult, profile, bind,
                      Except.bind, pure, Pure.pure, Except.pure] at success
                    subst resolved
                    simpa using hi
                | fullSource =>
                    apply resolveNamedProgramType_variablesBelow
                      (programTypesVariablesBelow_cons hi (programTypesVariablesBelow_nil next))
                    simpa [resolveProgramTypeExprFuel, innerResult, profile, bind, Except.bind]
                      using success
        | function keyword parameters returns =>
            cases parametersResult : resolveProgramTypeExprListFuel
                environment scope fuel parameters.elements with
            | error error =>
                simp [resolveProgramTypeExprFuel, parametersResult, bind,
                  Except.bind] at success
            | ok resolvedParameters =>
                cases returns with
                | none =>
                    simp [resolveProgramTypeExprFuel, parametersResult, bind,
                      Except.bind, pure, Pure.pure, Except.pure] at success
                    subst resolved
                    simp only [TypeSystem.Ty.variablesBelow_function_iff]
                    exact ⟨tupleProgramType_variablesBelow
                        (listInduction _ _ parametersResult),
                      tupleProgramType_variablesBelow
                        (programTypesVariablesBelow_nil next)⟩
                | some returns =>
                    cases returnsResult : resolveProgramTypeExprListFuel
                        environment scope fuel returns.elements with
                    | error error =>
                        simp [resolveProgramTypeExprFuel, parametersResult,
                          returnsResult, bind, Except.bind] at success
                    | ok resolvedReturns =>
                        simp [resolveProgramTypeExprFuel, parametersResult,
                          returnsResult, bind, Except.bind, pure, Pure.pure,
                          Except.pure] at success
                        subst resolved
                        simp only [TypeSystem.Ty.variablesBelow_function_iff]
                        exact ⟨tupleProgramType_variablesBelow
                            (listInduction _ _ parametersResult),
                          tupleProgramType_variablesBelow
                            (listInduction _ _ returnsResult)⟩
        | comptime keyword argumentsSpan inner =>
            cases innerResult : resolveProgramTypeExprFuel environment scope fuel inner with
            | error error =>
                simp [resolveProgramTypeExprFuel, innerResult, bind,
                  Except.bind] at success
            | ok resolvedInner =>
                simp [resolveProgramTypeExprFuel, innerResult, bind,
                  Except.bind, pure, Pure.pure, Except.pure] at success
                subst resolved
                simpa using resolveInduction _ _ innerResult
        | tuple elements =>
            cases elementsResult : resolveProgramTypeExprListFuel
                environment scope fuel elements with
            | error error =>
                simp [resolveProgramTypeExprFuel, elementsResult, bind,
                  Except.bind] at success
            | ok resolvedElements =>
                simp [resolveProgramTypeExprFuel, elementsResult, bind,
                  Except.bind, pure, Pure.pure, Except.pure] at success
                subst resolved
                exact tupleProgramType_variablesBelow
                  (listInduction _ _ elementsResult)
        | array element brackets =>
            cases elementResult : resolveProgramTypeExprFuel environment scope fuel element with
            | error error =>
                simp [resolveProgramTypeExprFuel, elementResult, bind,
                  Except.bind] at success
            | ok resolvedElement =>
                simp [resolveProgramTypeExprFuel, elementResult, bind,
                  Except.bind, pure, Pure.pure, Except.pure] at success
                subst resolved
                simpa [TypeSystem.Ty.array] using resolveInduction _ _ elementResult
        | error =>
            simp [resolveProgramTypeExprFuel, pure, Pure.pure,
              Except.pure] at success
            subst resolved
            exact TypeSystem.Ty.variablesBelow_error next
      · intro sources resolved success
        cases sources with
        | nil =>
            simp [resolveProgramTypeExprListFuel, pure, Pure.pure,
              Except.pure] at success
            subst resolved
            exact programTypesVariablesBelow_nil next
        | cons source rest =>
            cases headResult : resolveProgramTypeExprFuel
                environment scope fuel source with
            | error error =>
                simp [resolveProgramTypeExprListFuel, headResult, bind,
                  Except.bind] at success
            | ok resolvedHead =>
                cases tailResult : resolveProgramTypeExprListFuel
                    environment scope fuel rest with
                | error error =>
                    simp [resolveProgramTypeExprListFuel, headResult,
                      tailResult, bind, Except.bind] at success
                | ok resolvedTail =>
                    simp [resolveProgramTypeExprListFuel, headResult,
                      tailResult, bind, Except.bind, pure, Pure.pure,
                      Except.pure] at success
                    subst resolved
                    exact programTypesVariablesBelow_cons
                      (resolveInduction _ _ headResult)
                      (listInduction _ _ tailResult)

private theorem locateType_below {env t loc out n} (bounded : TypeSystem.Ty.VariablesBelow n t)
    (h : locateType env t loc = .ok out) : out.VariablesBelow n := by
  cases r : SourceArrayTypes.resolve env loc t with
  | error e => simp [locateType, r, Except.mapError, bind, Except.bind] at h
  | ok result =>
    simp [locateType, r, Except.mapError, bind, Except.bind, pure, Except.pure] at h
    exact h ▸ result.property n bounded

private theorem resolveLocatedTypes_variablesBelow (n : Nat) (env : ProgramEnvironment)
    (scope : ProgramTypeScope) (fuel : Nat) :
    (∀ s t, resolveLocatedType env scope fuel s = .ok t → t.VariablesBelow n) ∧
    (∀ ss ts, resolveLocatedTypes env scope fuel ss = .ok ts → ProgramTypesVariablesBelow n ts) := by
  obtain ⟨one, many⟩ := resolveProgramTypeFuel_variablesBelow n env scope fuel
  constructor
  · intro s t h
    cases raw : resolveProgramTypeExprFuel env scope fuel s with
    | error e => simp [resolveLocatedType, raw, Except.bind] at h
    | ok v => exact locateType_below (one _ _ raw) (by simpa [resolveLocatedType, raw, Except.bind] using h)
  · intro ss ts h
    cases raw : resolveProgramTypeExprListFuel env scope fuel ss with
    | error e => simp [resolveLocatedTypes, raw, Except.bind] at h
    | ok vs =>
      have each := many _ _ raw
      have mapped : vs.mapM (locateType env ·) = .ok ts := by
        simpa [resolveLocatedTypes, raw, Except.bind] using h
      clear h raw
      induction vs generalizing ts with
      | nil =>
        change Except.ok [] = Except.ok ts at mapped
        cases mapped
        exact programTypesVariablesBelow_nil n
      | cons v vs ih =>
        cases a : locateType env v with
        | error e => simp [List.mapM_cons, a, bind, Except.bind] at mapped
        | ok v' =>
          cases b : List.mapM (locateType env ·) vs with
          | error e => simp [List.mapM_cons, a, b, bind, Except.bind] at mapped
          | ok vs' =>
            simp [List.mapM_cons, a, b, bind, Except.bind, pure, Except.pure] at mapped
            subst ts
            exact programTypesVariablesBelow_cons (locateType_below (each _ (by simp)) a)
              (ih vs' (fun t ht => each t (List.mem_cons_of_mem _ ht)) b)

private theorem programTypesVariablesBelow_append
    {next : Nat} {left right : List TypeSystem.Ty}
    (leftBelow : ProgramTypesVariablesBelow next left)
    (rightBelow : ProgramTypesVariablesBelow next right) :
    ProgramTypesVariablesBelow next (left ++ right) := by
  intro type member
  rcases List.mem_append.mp member with member | member
  · exact leftBelow type member
  · exact rightBelow type member

private theorem programTypeApplicationSpine_variablesBelow
    {next : Nat} {type head : TypeSystem.Ty}
    {arguments : List TypeSystem.Ty}
    (typeBelow : type.VariablesBelow next)
    (spine : programTypeApplicationSpine type = (head, arguments)) :
    head.VariablesBelow next ∧
      ProgramTypesVariablesBelow next arguments := by
  induction type generalizing head arguments with
  | application function argument induction =>
      simp only [programTypeApplicationSpine] at spine
      cases functionSpine : programTypeApplicationSpine function with
      | mk functionHead functionArguments =>
          simp only [functionSpine] at spine
          injection spine with headEq argumentsEq
          subst head
          subst arguments
          have parts := (TypeSystem.Ty.variablesBelow_application_iff
            next function argument).mp typeBelow
          have functionParts := induction parts.1 functionSpine
          exact ⟨functionParts.1, programTypesVariablesBelow_append
            functionParts.2 (programTypesVariablesBelow_cons parts.2
              (programTypesVariablesBelow_nil next))⟩
  | «variable» metavariable
  | parameter metavariable
  | constructor metavariable
  | error =>
      simp only [programTypeApplicationSpine] at spine
      injection spine with headEq argumentsEq
      subst head
      subst arguments
      exact ⟨typeBelow, programTypesVariablesBelow_nil next⟩
  | function left right leftInduction rightInduction
  | product left right leftInduction rightInduction
  | mapping left right leftInduction rightInduction =>
      simp only [programTypeApplicationSpine] at spine
      injection spine with headEq argumentsEq
      subst head
      subst arguments
      exact ⟨typeBelow, programTypesVariablesBelow_nil next⟩
  | proxy inner induction
  | comptime inner induction =>
      simp only [programTypeApplicationSpine] at spine
      injection spine with headEq argumentsEq
      subst head
      subst arguments
      exact ⟨typeBelow, programTypesVariablesBelow_nil next⟩

private theorem programTypeAliasApplication_arguments_variablesBelow
    {next : Nat} {environment : ProgramEnvironment} {type : TypeSystem.Ty}
    {application : ProgramTypeAliasApplication}
    (typeBelow : type.VariablesBelow next)
    (found : programTypeAliasApplication? environment type = some application) :
    ProgramTypesVariablesBelow next application.arguments := by
  simp only [programTypeAliasApplication?] at found
  cases spine : programTypeApplicationSpine type with
  | mk head arguments =>
      have spineBelow := programTypeApplicationSpine_variablesBelow
        typeBelow spine
      simp only [spine] at found
      cases head with
      | constructor constructor =>
          cases constructor with
          | declaration id =>
              cases declarationResult : environment.declaration? id with
              | none => simp [declarationResult] at found
              | some declaration =>
                  simp only [declarationResult] at found
                  cases kindEq : declaration.kind <;>
                    cases sourceEq : declaration.source.value <;>
                    simp [kindEq, sourceEq] at found
                  case typeAlias.typeAlias alias =>
                    subst application
                    exact spineBelow.2
          | builtin builtin => simp at found
      | «variable» metavariable
      | parameter metavariable
      | application function argument
      | function parameter result
      | product left right
      | mapping key value
      | proxy inner
      | comptime inner
      | error => simp at found

private theorem stateTExcept_bind_success
    {σ α β ε : Type} {first : StateT σ (Except ε) α}
    {next : α → StateT σ (Except ε) β}
    {initial final : σ} {result : β}
    (success : (first >>= next).run initial = .ok (result, final)) :
    ∃ value middle,
      first.run initial = .ok (value, middle) ∧
        (next value).run middle = .ok (result, final) := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at success
  cases firstResult : first initial with
  | error error => simp [firstResult] at success
  | ok pair =>
      rcases pair with ⟨value, middle⟩
      refine ⟨value, middle, by simpa [StateT.run] using firstResult, ?_⟩
      simpa [StateT.run, firstResult] using success

private theorem stateTExcept_lift_success
    {σ α ε : Type} {computation : Except ε α}
    {initial final : σ} {result : α}
    (success : (liftM computation : StateT σ (Except ε) α).run initial =
      .ok (result, final)) :
    computation = .ok result ∧ final = initial := by
  change (StateT.lift computation).run initial =
    .ok (result, final) at success
  cases computation with
  | error error =>
      change Except.error error = Except.ok (result, final) at success
      simp at success
  | ok value =>
      change Except.ok (value, initial) = Except.ok (result, final) at success
      injection success with pairEq
      injection pairEq with resultEq finalEq
      exact ⟨congrArg (Except.ok (ε := ε)) resultEq, finalEq.symm⟩

private theorem programTypesVariablesBelow_zip_snd
    {next : Nat} {parameters : List TypeSystem.TypeParameterId}
    {arguments : List TypeSystem.Ty}
    (argumentsBelow : ProgramTypesVariablesBelow next arguments) :
    ProgramTypesVariablesBelow next ((parameters.zip arguments).map Prod.snd) := by
  intro type member
  simp only [List.mem_map] at member
  obtain ⟨entry, entryMember, typeEq⟩ := member
  subst type
  exact argumentsBelow entry.2 (List.of_mem_zip entryMember).2

private theorem consumeProgramTypeAliasNode_then_success
    {α : Type} {continuation : ProgramTypeAliasNormalizationM α}
    {nodeBudget remaining : Nat} {resolved : α}
    (success : (do
      consumeProgramTypeAliasNode
      continuation).run (nodeBudget + 1) = .ok (resolved, remaining)) :
    continuation.run nodeBudget = .ok (resolved, remaining) := by
  exact success

private theorem consumeProgramTypeAliasNode_zero_impossible
    {α : Type} {continuation : ProgramTypeAliasNormalizationM α}
    {remaining : Nat} {resolved : α}
    (success : (do
      consumeProgramTypeAliasNode
      continuation).run 0 = .ok (resolved, remaining)) : False := by
  change Except.error ProgramTypeResolutionError.aliasExpansionLimit =
    .ok (resolved, remaining) at success
  simp at success

private theorem stateTExcept_pure_success
    {σ α ε : Type} {value result : α} {initial final : σ}
    (success : (pure value : StateT σ (Except ε) α).run initial =
      .ok (result, final)) :
    result = value ∧ final = initial := by
  change Except.ok (value, initial) = Except.ok (result, final) at success
  injection success with pairEq
  injection pairEq with valueEq stateEq
  exact ⟨valueEq.symm, stateEq.symm⟩

private theorem stateTExcept_throw_impossible
    {σ α ε : Type} {error : ε} {initial final : σ} {result : α}
    (success : (throw error : StateT σ (Except ε) α).run initial =
      .ok (result, final)) : False := by
  change Except.error error = Except.ok (result, final) at success
  simp at success

private theorem stateTExcept_throw_then_impossible
    {σ α β ε : Type} {error : ε}
    {continuation : α → StateT σ (Except ε) β}
    {initial final : σ} {result : β}
    (success : (do
      let value ← (throw error : StateT σ (Except ε) α)
      continuation value).run initial = .ok (result, final)) : False := by
  obtain ⟨value, middle, thrown, continued⟩ :=
    stateTExcept_bind_success success
  exact stateTExcept_throw_impossible thrown

private theorem stateTExcept_map_success
    {σ α β ε : Type} {computation : StateT σ (Except ε) α}
    {transform : α → β} {initial final : σ} {result : β}
    (success : (do
      let value ← computation
      pure (transform value)).run initial = .ok (result, final)) :
    ∃ value, computation.run initial = .ok (value, final) ∧
      result = transform value := by
  obtain ⟨value, middle, computationSuccess, pureSuccess⟩ :=
    stateTExcept_bind_success success
  have pureProperties := stateTExcept_pure_success pureSuccess
  refine ⟨value, ?_, pureProperties.1⟩
  rw [pureProperties.2]
  exact computationSuccess

private theorem stateTExcept_map₂_success
    {σ α β γ ε : Type} {left : StateT σ (Except ε) α}
    {right : StateT σ (Except ε) β} {combine : α → β → γ}
    {initial final : σ} {result : γ}
    (success : (do
      let leftValue ← left
      let rightValue ← right
      pure (combine leftValue rightValue)).run initial =
        .ok (result, final)) :
    ∃ leftValue middle rightValue,
      left.run initial = .ok (leftValue, middle) ∧
        right.run middle = .ok (rightValue, final) ∧
          result = combine leftValue rightValue := by
  obtain ⟨leftValue, middle, leftSuccess, restSuccess⟩ :=
    stateTExcept_bind_success success
  obtain ⟨rightValue, rightSuccess, resultEq⟩ :=
    stateTExcept_map_success restSuccess
  exact ⟨leftValue, middle, rightValue, leftSuccess, rightSuccess, resultEq⟩

private theorem normalizeProgramTypeAliasesFuel_variablesBelow_mutual
    (next : Nat) (environment : ProgramEnvironment) :
    (∀ structuralFuel aliasDepth stack type nodeBudget resolved remaining,
        type.VariablesBelow next →
        (normalizeProgramTypeAliasesFuel environment structuralFuel aliasDepth
            stack type).run nodeBudget = .ok (resolved, remaining) →
        resolved.VariablesBelow next) ∧
      (∀ structuralFuel aliasDepth stack types nodeBudget resolved remaining,
        ProgramTypesVariablesBelow next types →
        (normalizeProgramTypeAliasListFuel environment structuralFuel aliasDepth
            stack types).run nodeBudget = .ok (resolved, remaining) →
        ProgramTypesVariablesBelow next resolved) := by
  apply normalizeProgramTypeAliasesFuel.mutual_induct
    (motive2 := fun structuralFuel aliasDepth stack types =>
      ∀ nodeBudget resolved remaining,
        ProgramTypesVariablesBelow next types →
        (normalizeProgramTypeAliasListFuel environment structuralFuel aliasDepth
            stack types).run nodeBudget = .ok (resolved, remaining) →
        ProgramTypesVariablesBelow next resolved)
  · intro aliasDepth stack type nodeBudget resolved remaining typeBelow success
    unfold normalizeProgramTypeAliasesFuel at success
    change Except.error ProgramTypeResolutionError.nestingLimit =
      .ok (resolved, remaining) at success
    simp at success
  · intro structuralFuel aliasDepth stack type aliasInduction typeInduction
      nodeBudget resolved remaining typeBelow success
    unfold normalizeProgramTypeAliasesFuel at success
    cases nodeBudget with
    | zero => exact (consumeProgramTypeAliasNode_zero_impossible success).elim
    | succ nodeBudget =>
        have continued := consumeProgramTypeAliasNode_then_success success
        cases applicationEq : programTypeAliasApplication? environment type with
        | some application =>
            simp only [applicationEq] at continued
            cases aliasDepth with
            | zero => exact (stateTExcept_throw_impossible continued).elim
            | succ remainingAliasDepth =>
                have aliasParts := aliasInduction application
                by_cases cyclic :
                    (stack.any fun active =>
                      decide (active = application.declaration.id)) = true
                · simp only [cyclic] at continued
                  exact (stateTExcept_throw_then_impossible continued).elim
                · simp only [cyclic] at continued
                  by_cases arityMismatch :
                      (application.declaration.genericParameters.length !=
                        application.arguments.length) = true
                  · simp only [arityMismatch] at continued
                    exact (stateTExcept_throw_then_impossible continued).elim
                  · simp only [arityMismatch] at continued
                    obtain ⟨normalizedArguments, afterArguments,
                        argumentsSuccess, afterArgumentsSuccess⟩ :=
                      stateTExcept_bind_success continued
                    obtain ⟨validated, afterValidation, validationSuccess,
                        afterValidationSuccess⟩ :=
                      stateTExcept_bind_success afterArgumentsSuccess
                    obtain ⟨rawBody, afterRaw, rawLiftSuccess,
                        normalizedSuccess⟩ :=
                      stateTExcept_bind_success afterValidationSuccess
                    have _validationResult :=
                      stateTExcept_lift_success validationSuccess
                    have rawResult := stateTExcept_lift_success rawLiftSuccess
                    have sourceArgumentsBelow :=
                      programTypeAliasApplication_arguments_variablesBelow
                        typeBelow applicationEq
                    have normalizedArgumentsBelow := aliasParts.1
                      nodeBudget normalizedArguments afterArguments
                      sourceArgumentsBelow argumentsSuccess
                    have rawBodyBelow :=
                      (resolveLocatedTypes_variablesBelow next environment
                        (ProgramTypeScope.ofDeclaration application.declaration)
                        (structuralFuel + 1)).1 _ _ rawResult.1
                    have substitutionBelow := parameterSubstitution_variablesBelow
                      (substitution :=
                        (programTypeAliasParameters application.declaration).zip
                          normalizedArguments)
                      (programTypesVariablesBelow_zip_snd
                        (parameters :=
                          programTypeAliasParameters application.declaration)
                        normalizedArgumentsBelow)
                      rawBodyBelow
                    exact aliasParts.2 normalizedArguments rawBody afterRaw
                      resolved remaining substitutionBelow normalizedSuccess
        | none =>
            simp only [applicationEq] at continued
            cases type with
            | «variable» metavariable
            | parameter metavariable
            | constructor metavariable
            | error =>
                have resultProperties := stateTExcept_pure_success continued
                rw [resultProperties.1]
                exact typeBelow
            | application function argument =>
                obtain ⟨normalizedFunction, middle, normalizedArgument,
                    functionSuccess, argumentSuccess, resultEq⟩ :=
                  stateTExcept_map₂_success continued
                rw [resultEq]
                have parts := (TypeSystem.Ty.variablesBelow_application_iff
                  next function argument).mp typeBelow
                exact (TypeSystem.Ty.variablesBelow_application_iff
                  next normalizedFunction normalizedArgument).mpr
                    ⟨typeInduction.1 _ _ _ parts.1 functionSuccess,
                      typeInduction.2 _ _ _ parts.2 argumentSuccess⟩
            | function parameter result =>
                obtain ⟨normalizedParameter, middle, normalizedResult,
                    parameterSuccess, resultSuccess, resultEq⟩ :=
                  stateTExcept_map₂_success continued
                rw [resultEq]
                have parts := (TypeSystem.Ty.variablesBelow_function_iff
                  next parameter result).mp typeBelow
                exact (TypeSystem.Ty.variablesBelow_function_iff
                  next normalizedParameter normalizedResult).mpr
                    ⟨typeInduction.1 _ _ _ parts.1 parameterSuccess,
                      typeInduction.2 _ _ _ parts.2 resultSuccess⟩
            | product left right =>
                obtain ⟨normalizedLeft, middle, normalizedRight,
                    leftSuccess, rightSuccess, resultEq⟩ :=
                  stateTExcept_map₂_success continued
                rw [resultEq]
                have parts := (TypeSystem.Ty.variablesBelow_product_iff
                  next left right).mp typeBelow
                exact (TypeSystem.Ty.variablesBelow_product_iff
                  next normalizedLeft normalizedRight).mpr
                    ⟨typeInduction.1 _ _ _ parts.1 leftSuccess,
                      typeInduction.2 _ _ _ parts.2 rightSuccess⟩
            | mapping key value =>
                obtain ⟨normalizedKey, middle, normalizedValue,
                    keySuccess, valueSuccess, resultEq⟩ :=
                  stateTExcept_map₂_success continued
                rw [resultEq]
                have parts := (TypeSystem.Ty.variablesBelow_mapping_iff
                  next key value).mp typeBelow
                exact (TypeSystem.Ty.variablesBelow_mapping_iff
                  next normalizedKey normalizedValue).mpr
                    ⟨typeInduction.1 _ _ _ parts.1 keySuccess,
                      typeInduction.2 _ _ _ parts.2 valueSuccess⟩
            | proxy inner =>
                obtain ⟨normalizedInner, innerSuccess, resultEq⟩ :=
                  stateTExcept_map_success continued
                rw [resultEq]
                simpa using typeInduction nodeBudget normalizedInner remaining
                  typeBelow innerSuccess
            | comptime inner =>
                obtain ⟨normalizedInner, innerSuccess, resultEq⟩ :=
                  stateTExcept_map_success continued
                rw [resultEq]
                simpa using typeInduction nodeBudget normalizedInner remaining
                  typeBelow innerSuccess
  · intro structuralFuel aliasDepth stack nodeBudget resolved remaining
      typesBelow success
    unfold normalizeProgramTypeAliasListFuel at success
    have resultProperties := stateTExcept_pure_success success
    rw [resultProperties.1]
    exact programTypesVariablesBelow_nil next
  · intro aliasDepth stack head tail nodeBudget resolved remaining
      typesBelow success
    unfold normalizeProgramTypeAliasListFuel at success
    change Except.error ProgramTypeResolutionError.nestingLimit =
      .ok (resolved, remaining) at success
    simp at success
  · intro structuralFuel aliasDepth stack type rest typeInduction restInduction
      nodeBudget resolved remaining typesBelow success
    rw [normalizeProgramTypeAliasListFuel] at success
    obtain ⟨normalizedHead, middle, normalizedTail, headSuccess,
        tailSuccess, resultEq⟩ := stateTExcept_map₂_success success
    rw [resultEq]
    exact programTypesVariablesBelow_cons
      (typeInduction _ _ _ (typesBelow type (by simp)) headSuccess)
      (restInduction _ _ _ (by
        intro candidate member
        exact typesBelow candidate (by simp [member])) tailSuccess)

private theorem normalizeProgramTypeAliasesFuel_variablesBelow
    (next : Nat) (environment : ProgramEnvironment) :
    ∀ structuralFuel aliasDepth stack type nodeBudget resolved remaining,
      type.VariablesBelow next →
      (normalizeProgramTypeAliasesFuel environment structuralFuel aliasDepth
          stack type).run nodeBudget = .ok (resolved, remaining) →
      resolved.VariablesBelow next :=
  (normalizeProgramTypeAliasesFuel_variablesBelow_mutual next environment).1

private theorem normalizeProgramTypeAliasListFuel_variablesBelow
    (next : Nat) (environment : ProgramEnvironment) :
    ∀ structuralFuel aliasDepth stack types nodeBudget resolved remaining,
      ProgramTypesVariablesBelow next types →
      (normalizeProgramTypeAliasListFuel environment structuralFuel aliasDepth
          stack types).run nodeBudget = .ok (resolved, remaining) →
      ProgramTypesVariablesBelow next resolved :=
  (normalizeProgramTypeAliasesFuel_variablesBelow_mutual next environment).2

private theorem runProgramTypeAliasNormalization_success
    {α : Type} {nodeBudget : Nat}
    {computation : ProgramTypeAliasNormalizationM α} {resolved : α}
    (success : runProgramTypeAliasNormalization nodeBudget computation =
      .ok resolved) :
    ∃ remaining, computation.run nodeBudget = .ok (resolved, remaining) := by
  unfold runProgramTypeAliasNormalization at success
  cases computationResult : computation.run nodeBudget with
  | error error =>
      simp [computationResult, bind, Except.bind] at success
  | ok pair =>
      rcases pair with ⟨value, remaining⟩
      simp [computationResult, bind, Except.bind, pure, Pure.pure,
        Except.pure] at success
      refine ⟨remaining, ?_⟩
      rw [← success]

private theorem checkProgramTypeArrays_ok {type resolved : TypeSystem.Ty}
    (checked : checkProgramTypeArrays type = .ok resolved) : type = resolved := by
  unfold checkProgramTypeArrays at checked
  split at checked
  · simpa only [pure, Except.pure, Except.ok.injEq] using checked
  · cases checked

private theorem checkProgramTypeArrayList_ok {types resolved : List TypeSystem.Ty}
    (checked : checkProgramTypeArrayList types = .ok resolved) : types = resolved := by
  unfold checkProgramTypeArrayList at checked
  split at checked
  · cases checked
  · simpa only [pure, Except.pure, Except.ok.injEq] using checked

/-- Successful resolution of one source type never manufactures a flexible
inference metavariable.  The arbitrary `next` bound makes this stronger than
mere closedness (`next = 0`) and suitable for later source-semantics bridges. -/
theorem resolveProgramTypeExprWithBudgets_success_variablesBelow
    (next : Nat) (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (structuralFuel aliasExpansionFuel : Nat) (source : Syntax.TypeExpr)
    {resolved : TypeSystem.Ty}
    (success : resolveProgramTypeExprWithBudgets environment scope
      structuralFuel aliasExpansionFuel source = .ok resolved) :
    resolved.VariablesBelow next := by
  unfold resolveProgramTypeExprWithBudgets at success
  cases validationResult : validateProgramTypeScope scope with
  | error error =>
      simp [validationResult, bind, Except.bind] at success
  | ok _unit =>
      cases rawResult :
          resolveLocatedType environment scope structuralFuel source with
      | error error =>
          simp [validationResult, rawResult, bind, Except.bind] at success
      | ok raw =>
          simp only [validationResult, rawResult, bind, Except.bind] at success
          cases checkedResult : runProgramTypeAliasNormalization aliasExpansionFuel
              (normalizeProgramTypeAliasesFuel environment structuralFuel
                aliasExpansionFuel [] raw) with
          | error error => simp [checkedResult] at success
          | ok normalized =>
              simp only [checkedResult] at success
              have normalizedEq := checkProgramTypeArrays_ok success
              subst normalized
              obtain ⟨remaining, normalizedResult⟩ :=
                runProgramTypeAliasNormalization_success checkedResult
              exact normalizeProgramTypeAliasesFuel_variablesBelow next environment
                structuralFuel aliasExpansionFuel [] raw aliasExpansionFuel resolved
                remaining
                ((resolveLocatedTypes_variablesBelow next environment scope
                  structuralFuel).1 source raw rawResult)
                normalizedResult

/-- Returning the unused constructor budget preserves the same bound on
flexible variables as ordinary single-type resolution. -/
theorem resolveConstructorField_success_variablesBelow
    (next : Nat) (env : ProgramEnvironment) (scope : ProgramTypeScope)
    (source : Syntax.TypeExpr) (nodes : Nat) {ty : TypeSystem.Ty} {left : Nat}
    (success : resolveConstructorField env scope source nodes = .ok (ty, left)) :
    ty.VariablesBelow next := by
  unfold resolveConstructorField at success
  cases validation : validateProgramTypeScope scope with
  | error e => simp [validation, bind, Except.bind] at success
  | ok u =>
    cases rawResult : resolveLocatedType env scope defaultProgramTypeResolutionFuel source with
    | error e => simp [validation, rawResult, bind, Except.bind] at success
    | ok raw =>
      cases expanded : (normalizeProgramTypeAliasesFuel env defaultProgramTypeResolutionFuel
          defaultProgramTypeAliasExpansionFuel [] raw).run nodes with
      | error e => simp [validation, rawResult, expanded, bind, Except.bind] at success
      | ok pair =>
        obtain ⟨normalized, remaining⟩ := pair
        cases checked : checkProgramTypeArrays normalized with
        | error e => simp [validation, rawResult, expanded, checked, bind, Except.bind] at success
        | ok result =>
          simp only [validation, rawResult, expanded, checked, bind, Except.bind,
            pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at success
          have normalizedEq : normalized = ty := (checkProgramTypeArrays_ok checked).trans success.1
          rw [← normalizedEq]
          exact normalizeProgramTypeAliasesFuel_variablesBelow next env
            defaultProgramTypeResolutionFuel defaultProgramTypeAliasExpansionFuel [] raw nodes
            normalized remaining ((resolveLocatedTypes_variablesBelow next env scope
              defaultProgramTypeResolutionFuel).1 source raw rawResult) expanded

/-- Successful list resolution preserves the source-order list while proving
that every resolved element is free of flexible inference metavariables. -/
theorem resolveProgramTypeExprListWithBudgets_success_variablesBelow
    (next : Nat) (environment : ProgramEnvironment) (scope : ProgramTypeScope)
    (structuralFuel aliasExpansionFuel : Nat)
    (sources : List Syntax.TypeExpr) {resolved : List TypeSystem.Ty}
    (success : resolveProgramTypeExprListWithBudgets environment scope
      structuralFuel aliasExpansionFuel sources = .ok resolved) :
    ∀ type ∈ resolved, type.VariablesBelow next := by
  unfold resolveProgramTypeExprListWithBudgets at success
  cases validationResult : validateProgramTypeScope scope with
  | error error =>
      simp [validationResult, bind, Except.bind] at success
  | ok _unit =>
      cases rawResult :
          resolveLocatedTypes environment scope structuralFuel sources with
      | error error =>
          simp [validationResult, rawResult, bind, Except.bind] at success
      | ok raw =>
          simp only [validationResult, rawResult, bind, Except.bind] at success
          cases checkedResult : runProgramTypeAliasNormalization aliasExpansionFuel
              (normalizeProgramTypeAliasListFuel environment structuralFuel
                aliasExpansionFuel [] raw) with
          | error error => simp [checkedResult] at success
          | ok normalized =>
              simp only [checkedResult] at success
              have normalizedEq := checkProgramTypeArrayList_ok success
              subst normalized
              obtain ⟨remaining, normalizedResult⟩ :=
                runProgramTypeAliasNormalization_success checkedResult
              exact normalizeProgramTypeAliasListFuel_variablesBelow next environment
                structuralFuel aliasExpansionFuel [] raw aliasExpansionFuel resolved
                remaining
                ((resolveLocatedTypes_variablesBelow next environment scope
                  structuralFuel).2 sources raw rawResult)
                normalizedResult

/-- Alias-body resolution, including declaration-rooted cycle tracking and
transparent expansion, cannot introduce a flexible inference metavariable. -/
theorem resolveProgramTypeAliasBodyWithBudgets_success_variablesBelow
    (next : Nat) (environment : ProgramEnvironment)
    (declaration : ProgramDeclaration)
    (structuralFuel aliasExpansionFuel : Nat) (source : Syntax.TypeExpr)
    {resolved : TypeSystem.Ty}
    (success : resolveProgramTypeAliasBodyWithBudgets environment declaration
      structuralFuel aliasExpansionFuel source = .ok resolved) :
    resolved.VariablesBelow next := by
  unfold resolveProgramTypeAliasBodyWithBudgets at success
  let scope := ProgramTypeScope.ofDeclaration declaration
  cases validationResult : validateProgramTypeScope scope with
  | error error =>
      simp [scope, validationResult, bind, Except.bind] at success
  | ok _unit =>
      cases rawResult :
          resolveLocatedType environment scope structuralFuel source with
      | error error =>
          simp [scope, validationResult, rawResult, bind, Except.bind] at success
      | ok raw =>
          simp only [scope, validationResult, rawResult, bind, Except.bind] at success
          cases checkedResult : runProgramTypeAliasNormalization aliasExpansionFuel
              (normalizeProgramTypeAliasesFuel environment structuralFuel
                aliasExpansionFuel [declaration.id] raw) with
          | error error => simp [checkedResult] at success
          | ok normalized =>
              simp only [checkedResult] at success
              have normalizedEq := checkProgramTypeArrays_ok success
              subst normalized
              obtain ⟨remaining, normalizedResult⟩ :=
                runProgramTypeAliasNormalization_success checkedResult
              exact normalizeProgramTypeAliasesFuel_variablesBelow next environment
                structuralFuel aliasExpansionFuel [declaration.id] raw
                aliasExpansionFuel resolved remaining
                ((resolveLocatedTypes_variablesBelow next environment scope
                  structuralFuel).1 source raw rawResult)
                normalizedResult

end Solcore.Frontend
