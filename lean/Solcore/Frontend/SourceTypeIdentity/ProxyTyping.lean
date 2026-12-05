import Solcore.Frontend.SourceInference.SourceProxy
import Solcore.SourceSemantics.Internal.Substitution.StructuralLaws

set_option autoImplicit false

namespace Solcore.SourceSemantics.SourceInferenceSoundness

open Frontend SourceInference TypeSystem

/-- An admissible phantom argument gives an admissible proxy type at its selected identity. -/
theorem proxyWitness_typeAdmissible {signatures : ProgramSignatures} {context : Context}
    {inner : Ty} (witness : Detail.ProxyWitness signatures) (substitution : Substitution)
    (same : context.signatures = signatures) (argument : TypeAdmissible context (substitution.apply inner)) :
    TypeAdmissible context (substitution.apply (witness.type inner)) := by
  cases witness with
  | primitive => exact .proxy argument
  | declared dataType ctor member ctorMember arity nullary =>
      change TypeAdmissible context (Ty.nominal dataType.id [substitution.apply inner])
      exact ⟨argument.binders, .nominal dataType [substitution.apply inner] (same ▸ member) arity.symm
        (.cons (argument.typeWellScopedWithin fun _ h =>
          (Ty.mem_freeVariables_application_iff ..).mpr (.inr h)) .nil)⟩

/-- Both representations of a source proxy have an ordinary empty requirement
layout. Its nominal representation is a cataloged nullary constructor. -/
theorem proxyWitness_hasRawType {signatures : ProgramSignatures} {context : Context}
    {source : TypedSource} {inner : Ty} (witness : Detail.ProxyWitness signatures)
    (substitution : Substitution) (catalog : SignatureCatalogWellFormed context.signatures)
    (same : context.signatures = signatures) (argument : TypeAdmissible context (substitution.apply inner)) :
    ExpressionFormHasRawType source context ((witness.form inner).applySubstitution substitution)
        (substitution.apply (witness.type inner)) (.ordinary []) ∧
      TypeAdmissible context (substitution.apply (witness.type inner)) := by
  have admissible := proxyWitness_typeAdmissible witness substitution same argument
  cases witness with
  | primitive => exact ⟨.proxy argument, admissible⟩
  | declared dataType ctor member ctorMember arity nullary =>
      have member' : dataType ∈ context.signatures.dataTypes := same ▸ member
      have valid := DataConstructorInstantiation.Admissible.instantiateDataConstructor_applySubstitution
        (arguments := [inner]) catalog member' ctorMember substitution admissible
      refine ⟨ExpressionFormHasRawType.constructor valid ?_, admissible⟩
      simpa [Detail.instantiateDataConstructor, DataConstructorInstantiation.applySubstitution, nullary]
        using (ExpressionsHaveTypes.nil (source := source) (context := context))

end Solcore.SourceSemantics.SourceInferenceSoundness
