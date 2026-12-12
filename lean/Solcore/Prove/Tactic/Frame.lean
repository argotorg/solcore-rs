import Solcore.Prove.Tactic.Run
import Solcore.Prove.Determinism.Entry
import Solcore.Prove.Load.Command

/-! The frame of a loaded body, needed to lift a law to every run at an entry
(`Returns.atEntry`, `Reverts.atEntryExact`). Each form takes the library's namespace `L`, as
`solcore_load L` or the generated loader named it, and reads `L.faultCatalog` and `L`'s own
lists; it names no library of its own. -/

namespace Solcore.Prove.Tactic
open SourceSemantics

/-- An entry of a library's own part of a list is in the whole program's list. -/
theorem own_mem {α : Type} {base own : List α} {x : α} (n : Nat) (h : own[n]? = some x) :
    x ∈ base ++ own :=
  List.mem_append_right _ (List.mem_of_getElem? h)

open Lean Elab Term Meta in
/-- `solcore_own_at% L C`: `L[solcore_position% C]? = some C`, for `L` one of a library's own
lists. Its proof is `rfl` checked by the kernel alone: the elaborator's reduction of a position
past a few hundred reaches the recursion limit. -/
elab "solcore_own_at% " list:term:max entry:ident : term => do
  let statement ← elabType (← `(($list)[solcore_position% $entry]? = some $entry))
  let value ← elabTerm entry none
  mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[value])) statement

open Lean in
/-- `L.suffix`, for `L` as written, even inside another macro. Unlike `Project.Entry.field` it
erases macro scopes, so a library named inside a macro (`std_function_frame`) still resolves. -/
private def part (library : Ident) (suffix : Name) : Ident :=
  Lean.mkIdentFrom library (library.getId.eraseMacroScopes ++ suffix)

/-- `solcore_method_frame L M`: the frame of the prepared body of method `M` of library `L`, at
no type arguments. `M` is the method as the loader names it, without a suffix:
`Sol.Std.std.«impl#Add<uint256>».add`, whose signature is `M.signature`. The command finds
`M`'s impl, the impl's trait, the trait's definition and `M`'s position among the impl's methods
in what `L` loaded, and fails with what it did not find. -/
syntax (name := methodFrame) "solcore_method_frame " ident ident : term

open Lean Elab Term Meta in
@[term_elab methodFrame] def elabMethodFrame : TermElab := fun stx expectedType? => do
  let library : Ident := ⟨stx[1]⟩
  let method : Ident := ⟨stx[2]⟩
  let libraryName := library.getId.eraseMacroScopes
  let loaded := Load.libraries.getState (← getEnv)
  let some entry := (Load.namesIn libraryName (← getCurrNamespace)).findSome? fun name =>
      loaded.find? (·.namespaceName == name)
    | throwErrorAt library "no library is loaded as {libraryName}"
  let signatureName := method.getId.eraseMacroScopes ++ `signature
  let signature ← try realizeGlobalConstNoOverload (mkIdentFrom method signatureName)
    catch _ => throwErrorAt method "there is no constant {signatureName}"
  let constant (name : String) : Name := Load.leanName entry.namespaceName name
  let entries := entry.library
  let some (function, impl, _) := entries.methodFunctions.find? fun (function, _, _) =>
      constant function ++ `signature == signature
    | throwErrorAt method "{signature} is no impl method's signature of library {entry.namespaceName}"
  let some (_, implSignature) := entries.implementations.find? (·.1 == impl)
    | throwErrorAt method "the impl {impl} of {function} is not among {entry.namespaceName}'s impls"
  let siblings := (entries.methodFunctions.filter (·.2.1 == impl)).map (·.1)
  let some position := siblings.findIdx? (· == function)
    | throwErrorAt method "{function} is not among the methods of impl {impl}"
  let some methodSignature := implSignature.methods[position]?
    | throwErrorAt method "impl {impl} has no method at position {position}"
  unless implSignature.parameters.isEmpty && methodSignature.typeParameters.isEmpty do
    throwErrorAt method "{function} or its impl {impl} has type parameters; the frame is at no type arguments"
  let traitDeclaration := methodSignature.traitMethod.trait
  let some (trait, _) := entries.traits.find? (·.2.id == traitDeclaration)
    | throwErrorAt method "the trait of {function} is not among {entry.namespaceName}'s own traits"
  unless entry.methods.contains function do
    throwErrorAt method "the body of {function} is not loaded (see #solcore_left_out)"
  let ident (name : Name) : Ident := mkCIdentFrom method name
  let implId := ident (constant impl ++ `signature)
  let methodId := ident signature
  let traitIdent := ident (constant trait ++ `signature)
  let definitionId := ident (constant function ++ `definition)
  let lib (suffix : Name) : Ident := mkIdentFrom library (entry.namespaceName ++ suffix)
  let own (suffix : Name) : Ident := mkIdentFrom library (entry.own ++ suffix)
  let k := Syntax.mkNumLit (toString position)
  elabTerm (← `(Solcore.Prove.Determinism.method_frame (impl := $implId) (method := $methodId)
      (trait := $traitIdent) (σ := []) $(lib `faultCatalog.bodies)
      (.intro
        (implementation_mem := Solcore.Prove.Tactic.own_mem _
          (solcore_own_at% $(own `signatures.implementations) $implId))
        (method_mem := List.mem_of_getElem? (i := $k) rfl)
        (trait_mem := Solcore.Prove.Tactic.own_mem _
          (solcore_own_at% $(own `signatures.traits) $traitIdent))
        (trait_owner := rfl)
        (definition_mem := Solcore.Prove.Tactic.own_mem _
          (solcore_own_at% $(own `methods) $definitionId))
        (definition_id := rfl) (owner_eq := rfl) (substitution_exact := by decide)
        (substitution_range := fun _ _ h => nomatch h)
        (source_eq := rfl) (result_eq := rfl) (context_eq := rfl)))) expectedType?

/-- `solcore_function_frame L A`: the frame of the body prepared as `A` (`solcore_prepare … as A`)
from a function of library `L`. -/
macro "solcore_function_frame " library:ident label:ident : term =>
  `(Solcore.Prove.Determinism.function_frame $(part library `faultCatalog.bodies)
      (Solcore.Prove.Eval.functionInstance?_sound
        ($(Lean.mkIdentFrom label (label.getId ++ `instance_eq)) _ (.refl _))))

end Solcore.Prove.Tactic
