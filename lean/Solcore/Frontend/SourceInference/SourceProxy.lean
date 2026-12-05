import Solcore.Frontend.SourceInference.Types

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

def instantiateDataConstructor
    (dataType : ProgramDataSignature)
    (constructor : ProgramDataConstructorSignature)
    (arguments : List Ty) : DataConstructorInstantiation :=
  let parameterSubstitution := dataType.parameters.zip arguments
  {
    constructor := constructor.id
    parameterSubstitution
    payloadTypes := constructor.payloadTypes.map fun type =>
      TypeSystem.ParameterSubstitution.apply parameterSubstitution type
    resultType := Ty.nominal dataType.id arguments
  }

/-- Whether the current module sees a data type's constructor of that name: the type is its own,
or an import makes the constructor visible, as a constructor call or pattern takes it. -/
def dataConstructorVisibleHere (context : Context) (dataType : ProgramDataSignature)
    (name : String) : Bool :=
  decide (dataType.id.moduleId = context.scope.currentModule) ||
    match buildProgramImports context.environment context.scope.currentModule with
    | .error _ => false
    | .ok visibility =>
        match visibility.constructorVisibilityForDeclaration? dataType.id with
        | some (.visible names) => names.contains name
        | _ => false

/-- The representation of a proxy expression, together with its catalog evidence. -/
inductive ProxyWitness (signatures : ProgramSignatures) where
  | primitive
  | declared (dataType : ProgramDataSignature) (ctor : ProgramDataConstructorSignature)
      (member : dataType ∈ signatures.dataTypes) (ctorMember : ctor ∈ dataType.constructors)
      (arity : dataType.parameters.length = 1) (nullary : ctor.payloadTypes = [])

namespace ProxyWitness

def type {signatures : ProgramSignatures} : ProxyWitness signatures → Ty → Ty
  | .primitive, inner => .proxy inner
  | .declared dataType .., inner => Ty.nominal dataType.id [inner]

def form {signatures : ProgramSignatures} : ProxyWitness signatures → Ty → ExpressionForm
  | .primitive, inner => .proxy inner
  | .declared dataType ctor .., inner =>
      .constructor (instantiateDataConstructor dataType ctor [inner]) []

@[simp] theorem references {signatures : ProgramSignatures} (witness : ProxyWitness signatures)
    (inner : Ty) : (witness.form inner).references = [] := by
  cases witness <;> rfl

theorem type_variablesBelow {signatures : ProgramSignatures} (witness : ProxyWitness signatures)
    {inner : Ty} {next : Nat} (below : inner.VariablesBelow next) :
    (witness.type inner).VariablesBelow next := by
  cases witness <;> simpa [type, Ty.nominal, Ty.applyMany] using below

end ProxyWitness

private def expectedProxy? (context : Context) : Option Ty → Option (Resolved.DeclarationId × Ty)
  | some (.application (.constructor (.declaration id)) argument) => do
      let dataType ← context.signatures.dataType? id
      guard (dataType.name == "Proxy")
      return (id, argument)
  | _ => none

private def canonicalProxyId (context : Context) : Except Error Resolved.DeclarationId := do
  let env := context.environment
  let some decl := SourceTypeItem.proxy.declaration? env
    | throw (.typeResolution (.unknownTypeName ["Proxy"]))
  let entry := env.sourceEntry?.getD context.scope.currentModule
  unless (reachableProgramModules env entry).contains decl.id.moduleId do
    throw (.typeResolution (.unknownTypeName ["Proxy"]))
  return decl.id

private def visibleProxyId (context : Context) : Except Error Resolved.DeclarationId := do
  let env := context.environment
  let owner := context.scope.currentModule
  if context.scope.genericParameters.contains "Proxy" then return ← canonicalProxyId context
  let locals := env.localTypesNamed owner "Proxy"
  let candidates ← if locals.isEmpty then do
      let imports ← (buildProgramImports env owner).mapError .importVisibility
      pure (imports.typesNamed "Proxy")
    else pure locals
  match candidates with
  | [decl] => if decl.kind == .enum then return decl.id else canonicalProxyId context
  | [] => canonicalProxyId context
  | decls => throw (.typeResolution (.ambiguousTypeName ["Proxy"] (decls.map (·.id))))

/-- Resolve `@T` at its expectation, then in the lexical environment. Std's
canonical witness is available when an import hides its constructor.
Other declarations require constructor visibility at this use. -/
def resolveProxyWitness (context : Context) (inner : Ty) (expected : Option Ty) :
    Except Error (ProxyWitness context.signatures) := do
  if context.environment.profile == .compiler then return .primitive
  let selected := expectedProxy? context expected
  let id ← match selected with
    | some (id, _) => pure id
    | none => visibleProxyId context
  match found : context.signatures.dataType? id with
  | none => throw (.unknownConstructor [] "Proxy")
  | some dataType =>
      let canonical := (context.environment.declaration? id).any SourceTypeItem.proxy.isDeclaration
      unless canonical || dataConstructorVisibleHere context dataType "Proxy" do
        throw (.unknownConstructor [] "Proxy")
      if arity : dataType.parameters.length = 1 then
        match foundCtor : dataType.constructors.find? (·.name == "Proxy") with
        | none => throw (.unknownConstructor [] "Proxy")
        | some ctor =>
            if empty : ctor.payloadTypes = [] then
              -- The expected Proxy's argument is an equality constraint. The ordinary
              -- recorder installs the unifier after this check.
              if let some (_, argument) := selected then
                let _ ← (Unification.unify [⟨inner, argument⟩]).mapError .unification
              return .declared dataType ctor (List.mem_of_find?_eq_some found)
                (List.mem_of_find?_eq_some foundCtor) arity empty
            else throw (.constructorArityMismatch ctor.id ctor.payloadTypes.length 0)
      else throw (.typeResolution (.typeArityMismatch ["Proxy"] dataType.parameters.length 1))

end Solcore.Frontend.SourceInference.Detail
