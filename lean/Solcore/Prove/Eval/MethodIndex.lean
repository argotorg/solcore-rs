import Solcore.Prove.Eval.Method
import Solcore.Prove.Load.Lookup

/-! Positional method selection for a loaded prefix and every program extending it: a trait's
method and a builtin `Int` implementation's `fromInteger`. -/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend Solcore.SourceSemantics

/-- Cached once in the prefix. Even if the extension repeats a key, the indexed entry
is still the evaluator's first hit on all four lists. -/
theorem methodEntry?_of_indices {base program : SourceSemantics.Program}
    (ext : base.Extends program) (distinct : Load.ProgramDistinct base)
    {goal : ProgramPredicate} {entry : MethodEntry} {implIndex traitIndex methodIndex bodyIndex : Nat}
    (implAt : base.signatures.implementations[implIndex]? = some entry.implementation)
    (traitAt : base.signatures.traits[traitIndex]? = some entry.trait)
    (methodAt : entry.implementation.methods[methodIndex]? = some entry.method)
    (bodyAt : base.methods[bodyIndex]? = some entry.definition)
    (methodNames : (entry.implementation.methods.map (·.name)).Nodup)
    (bodyIds : (base.methods.map (·.id)).Nodup)
    (traitId : goal.trait = .declaration entry.trait.id)
    (bodyId : entry.definition.id = entry.method.id) :
    methodEntry? program goal entry.implementation.id entry.method.name = some entry := by
  have impl : findImplementation? program entry.implementation.id = some entry.implementation :=
    Load.find?_of_prefix ext.implementations (Load.find?_key_of_getElem? distinct.implementations implAt)
  have trait : findTrait? program entry.trait.id = some entry.trait :=
    Load.find?_of_prefix ext.traits (Load.find?_key_of_getElem? distinct.traits traitAt)
  have method : findMethod? entry.implementation entry.method.name = some entry.method :=
    Load.find?_key_of_getElem? methodNames methodAt
  have body : findMethodDefinition? program entry.definition.id = some entry.definition :=
    Load.find?_of_prefix ext.methods (Load.find?_key_of_getElem? bodyIds bodyAt)
  rw [bodyId] at body
  simp only [methodEntry?, traitId, impl, trait, method, body]

/-- The entry of a builtin `Int` implementation's `fromInteger`, cached once in the prefix: its
implementation and definition at these positions are the evaluator's first hits in every
extension. -/
theorem integerEntry?_of_indices {base program : SourceSemantics.Program}
    (ext : base.Extends program) (distinct : Load.ProgramDistinct base)
    {entry : IntegerEntry} {implIndex bodyIndex : Nat}
    (implAt : base.signatures.implementations[implIndex]? = some entry.implementation)
    (methodFound : findMethod? entry.implementation "fromInteger" = some entry.method)
    (bodyAt : base.methods[bodyIndex]? = some entry.definition)
    (bodyId : entry.definition.id = entry.method.id) :
    integerEntry? program entry.implementation.id = some entry := by
  have impl : findImplementation? program entry.implementation.id = some entry.implementation :=
    Load.find?_of_prefix ext.implementations (Load.find?_key_of_getElem? distinct.implementations implAt)
  have body : findMethodDefinition? program entry.definition.id = some entry.definition :=
    Load.find?_of_prefix ext.methods (Load.find?_key_of_getElem? distinct.methods bodyAt)
  rw [bodyId] at body
  simp only [integerEntry?, impl, methodFound, body]

end Solcore.Prove.Eval
