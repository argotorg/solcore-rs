import Solcore.Frontend.ProgramChecking

/-! Declaration-site and use-site evidence for native full-source checking. -/
namespace Solcore.Frontend.FullSourceEvidence
open SourceInference

/-- Each head superclass must also have an answer in the defining module while its written
prerequisites are the givens. Check this before accepting any use. The implementation gives the
superclass from its own head and premises: a default that another default could take over once the
type parameters are known (`resolve`'s undecided default) refuses it here. A superclass that two of
its premises reach is one dictionary, as in the Rust compiler's `check_superclass_instances`; two
implementations that both give it are ambiguous. -/
def superclassErrors (env : ProgramEnvironment) (s : ProgramSignatures) : List ProgramCheckError := Id.run do
  let table := scope env s
  let mut errors := []
  for i in s.implementations do
    let givens := superclassClosure s.traits i.declaredWherePredicates
    for g in superclassPredicatesIn s.traits i.head do
      if i.declaredWherePredicates.contains g then continue
      let problem := match resolveDetailed table i.id.moduleId 32 givens g with
        | .ok (some _) => none
        | .ok none => some SuperclassFailure.noImplementation
        | .error (.undecided goal chosen rival) =>
          let site := Syntax.SourceSpan.cover i.source.value.traitName.span i.source.value.headArguments.span
          some (.undecided goal chosen rival site)
        | .error (.search (.ambiguous ..)) => some .ambiguous
        | .error (.search (.incompleteCandidates ..)) => some .undetermined
        | .error _ => some .gaveUp
      if let some why := problem then errors := .missingSuperclassInstance i.id g why :: errors
  return errors.reverse

/-- Check a method against its defining prefix. Publication retains these rules
in the definition when more libraries are appended. -/
def checkMethodBody (env : ProgramEnvironment) (definingPrefix : ProgramSignatures)
    (target : ImplementationMethodCheckTarget) (fuel : Nat := 1024) :
    Except ProgramCheckError CheckedImplementationMethod := do
  let i := target.implementation
  let m := target.method
  let signature ← match definingPrefix.trait? m.traitMethod.trait with
    | some tr => pure (i.functionSignatureOfMethodWithTrait tr m)
    | none =>
      if i.head.trait == .builtin .int then pure (i.functionSignatureOfMethod m)
      else throw (.signature (.traitCatalogUnavailable i.id m.traitMethod.trait))
  let checked ← (checkFullSourceFunctionBody env definingPrefix signature fuel).mapError (.methodInference m.id)
  return { id := m.id, checked, headerRules := definingPrefix.resolutionRules }

end Solcore.Frontend.FullSourceEvidence
