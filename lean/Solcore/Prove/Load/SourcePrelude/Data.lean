import Solcore.Prove.Load.Fragment
import Solcore.Frontend.SourcePrelude.Head

/-! The native typed prefix and the dictionaries supplied by a source suffix. -/

namespace Solcore.Prove.Load.SourcePrelude
open Frontend SourceInference TypeSystem SourceSemantics

def module : Workspace.ModuleId := libraryModule .standard builtinSumPath (by decide)
def sumId : Resolved.DeclarationId := ⟨module, 1⟩
def invokeId : Resolved.DeclarationId := ⟨module, 2⟩
def strId : Resolved.DeclarationId := ⟨module, 3⟩

private def sum : ProgramDataSignature := {
  id := sumId, name := "sum", parameters := parametersOf sumId 2, source := emptyEnumDecl
  constructors := [⟨⟨sumId, 0⟩, "inl", [.parameter ⟨sumId, 0⟩], emptyEnumConstructor⟩,
                   ⟨⟨sumId, 1⟩, "inr", [.parameter ⟨sumId, 1⟩], emptyEnumConstructor⟩] }

private def trait (id : Resolved.DeclarationId) (name method : String) (n : Nat)
    (parameters : List ProgramFunctionParameter) (result : Ty) : ProgramTraitSignature := {
  id, name, parameters := parametersOf id n, wherePredicates := [], source := emptyTraitDecl
  methods := [{id := ⟨id, 0⟩, name := method, parameters, returnTypes := [result]
               returnComptime := false, wherePredicates := [], source := emptyTraitMethod}] }

def invokeTrait := trait invokeId "invokable" "invoke" 3
  [⟨"self", .parameter ⟨invokeId, 0⟩, false⟩, ⟨"args", .parameter ⟨invokeId, 1⟩, false⟩]
  (.parameter ⟨invokeId, 2⟩)

def strTrait := trait strId "Str" "fromString" 1 [⟨"s", .string, false⟩] (.parameter ⟨strId, 0⟩)

/-- Check native methods with the same ordered prefix they will see in the published
program. A workspace may already contain some inherited source implementations. -/
def withInheritedImplementations (inherited : List ProgramImplementationSignature)
    (signatures : ProgramSignatures) : ProgramSignatures :=
  let ids := inherited.map (·.id)
  let own := signatures.implementations.filter (!ids.contains ·.id)
  let rules := signatures.implRules.filter fun r => match r.id with
    | .declaration id => !ids.contains id
    | .builtin _ => true
  {signatures with implementations := inherited ++ own, implRules := inherited.map (·.implRule) ++ rules}

/-- Supply dictionaries requested by selected callable values. Their reserved source identities agree
with those attached by native evidence selection. The prefix's complete public manifest serves as the index. -/
def supply (arities : List Nat) (inherited : List (String × Kind × Resolved.DeclarationId))
    : List (String × Callable.Dictionary) :=
  let needed := arities.eraseDups.mergeSort.filter fun n =>
    !inherited.any (fun (name, kind, _) => kind == .implementation && name == invokableImplName n)
  needed.map fun arity => (invokableImplName arity, Callable.dictionary invokeId
    (Frontend.SourcePrelude.Callable.dictionaryId invokeId arity) arity)

def fragment : Fragment := Id.run do
  let dicts := supply Callable.initialArities []
  let impls := dicts.map (·.2.signature)
  let signatures : ProgramSignatures := {
    functions := [], implRules := impls.map (·.implRule), implementations := impls
    traits := [invokeTrait, strTrait], dataTypes := [sum], contracts := [] }
  let ds := [(sumName, Kind.data, sumId), (invokableName, .trait, invokeId), (strName, .trait, strId)] ++
    dicts.map fun (name, d) => (name, .implementation, d.signature.id)
  let methods := dicts.map fun (name, d) => (name ++ ".invoke", d.method.id)
  return {identity := ⟨preludeName, preludeHash⟩, dependency := none, module
          names := ⟨ds.toArray, methods.toArray⟩, program := {
            signatures, functions := [], methods := dicts.map (·.2.method) } }

private def selected : TypedTraitResolution.Evidence → List Nat
  | .byAssumption _ => []
  | .byImpl goal owner premises =>
    let own := match goal.trait, owner with
      | .declaration trait, .declaration id =>
        let first := Frontend.SourcePrelude.Callable.dictionaryId invokeId 0
        if trait == invokeId && id.moduleId == first.moduleId && id.declarationIndex >= first.declarationIndex then
          [id.declarationIndex - first.declarationIndex] else []
      | _, _ => []
    own ++ premises.flatMap selected
termination_by e => sizeOf e

/-- Install just the ordinary dictionaries named by this suffix's selected evidence,
including selections below another implementation. Imported manifests avoid duplication. -/
def extendFragment (suffix : Fragment) (inherited : List (String × Kind × Resolved.DeclarationId)) : Fragment := Id.run do
  let bodies := suffix.program.functions.map (·.body) ++ suffix.program.methods.map (·.body)
  let arities := bodies.flatMap fun body => body.solvedRequirements.flatMap fun r =>
    match r.evidence with
    | .assumption _ => []
    | .implementation e => selected e
  let dicts := supply arities (inherited ++ suffix.names.declarations.toList)
  if dicts.isEmpty then return suffix
  let impls := dicts.map (·.2.signature)
  let methods := dicts.map (·.2.method)
  let declarations := suffix.names.declarations ++ dicts.toArray.map fun (n,d) => (n, .implementation, d.signature.id)
  let methodNames := suffix.names.methods ++ dicts.toArray.map fun (n,d) => (n ++ ".invoke", d.method.id)
  let sig := suffix.program.signatures
  let signatures := {sig with
    implementations := sig.implementations ++ impls
    implRules := sig.implRules ++ impls.map (·.implRule)}
  return {suffix with
    names := ⟨declarations, methodNames⟩
    scope := .declarations (declarations.toList.map (·.2.2))
    program := {suffix.program with methods := suffix.program.methods ++ methods, signatures}}

end Solcore.Prove.Load.SourcePrelude
