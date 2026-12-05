import Solcore.Prove.Load.Command
import Solcore.Prove.Eval.Method

/-! Indexed method selection for proofs over a loaded program and its extensions. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Solcore.Frontend Solcore.SourceSemantics

/-- Positions in the loaded program. Only `method` is relative to its implementation. -/
structure MethodIndex where
  implementation : Nat
  trait : Nat
  method : Nat
  definition : Nat
  deriving Lean.ToExpr

/-- Check the four entries at these positions against the evaluator's query. The method
name must select the first match even if an implementation repeats a name. -/
def MethodIndex.lookup? (i : MethodIndex) (base : Program) (goal : ProgramPredicate)
    (id : Resolved.DeclarationId) (name : String) : Option Eval.MethodEntry := do
  let impl ← base.signatures.implementations[i.implementation]?
  let trait ← base.signatures.traits[i.trait]?
  let method ← impl.methods[i.method]?
  let body ← base.methods[i.definition]?
  if impl.id = id ∧ goal.trait = .declaration trait.id ∧ body.id = method.id ∧
      impl.methods.findIdx? (fun m => decide (m.name = name)) = some i.method then
    return ⟨impl, trait, method, body⟩
  else none

/-- One indexed lookup in the loaded program rewrites the evaluator's search in every
extension, even when the suffix defines the same identity again. -/
theorem MethodIndex.methodEntry?_of_extends {i : MethodIndex} {base p : Program}
    (ext : base.Extends p) (distinct : ProgramDistinct base) {goal : ProgramPredicate}
    {id : Resolved.DeclarationId} {name : String} {entry : Eval.MethodEntry}
    (atIndex : i.lookup? base goal id name = some entry) :
    Eval.methodEntry? p goal id name = some entry := by
  simp only [lookup?, Option.bind_eq_bind, Option.bind_eq_some_iff] at atIndex
  obtain ⟨impl, hi, trait, ht, method, hm, body, hd, found⟩ := atIndex
  split at found <;> cases found
  obtain ⟨rfl, goalTrait, idEq, first⟩ := ‹_ ∧ _ ∧ _ ∧ _›
  have imp : Eval.findImplementation? p impl.id = some impl :=
    find?_of_prefix ext.implementations (find?_key_of_getElem? distinct.implementations hi)
  have tr : Eval.findTrait? p trait.id = some trait :=
    find?_of_prefix ext.traits (find?_key_of_getElem? distinct.traits ht)
  have defn : Eval.findMethodDefinition? p body.id = some body :=
    find?_of_prefix ext.methods (find?_key_of_getElem? distinct.methods hd)
  have sig : Eval.findMethod? impl name = some method := by
    rw [Eval.findMethod?, List.find?_eq_bind_findIdx?_getElem?, first]
    exact hm
  simp only [Eval.methodEntry?, goalTrait, imp, tr, sig, ← idEq, defn]

/-- The positions of a loaded method in its library's program, including the libraries
below it. A trait can belong to any library in that chain. -/
def Loaded.methodIndex? (entry : Loaded) (loaded : Array Loaded) (constant : Lean.Name) :
    Option MethodIndex := do
  let body ← entry.methods.findIdx? (fun n => leanName entry.namespaceName n ++ `definition == constant)
  let name ← entry.methods[body]?
  let (_, implName, method) ← entry.library.methodFunctions.find? (·.1 == name)
  let impl ← entry.library.implementations.findIdx? (·.1 == implName)
  let (_, signature) ← entry.library.implementations[impl]?
  let .declaration traitId := signature.head.trait | none
  let under ← entry.under.mapM fun ns => loaded.find? (·.namespaceName == ns)
  let traits := (under.push entry).flatMap (·.library.traits)
  let trait ← traits.findIdx? (·.2.id == traitId)
  return { implementation := under.foldl (fun n l => n + l.library.implementations.size) 0 + impl
           trait, method, definition := under.foldl (fun n l => n + l.methods.size) 0 + body }

open Lean Elab Term in
/-- `solcore_method_index% F.definition` in the program of the library defining `F`. -/
elab "solcore_method_index% " id:ident : term => do
  let constant ← realizeGlobalConstNoOverloadWithInfo id
  let loaded := libraries.getState (← getEnv)
  let some index := loaded.findSome? (·.methodIndex? loaded constant)
    | throwErrorAt id "{constant} is not a loaded definition of a declared trait's method"
  return toExpr index

end Solcore.Prove.Load
