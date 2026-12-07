import Solcore.Prove.Tactic.Run
import Solcore.Prove.Determinism.Entry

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
/-- `L.suffix`, for `L` as written, even inside another macro. -/
private def part (library : Ident) (suffix : Name) : Ident :=
  Lean.mkIdentFrom library (library.getId.eraseMacroScopes ++ suffix)

/-- `solcore_method_frame L I M T D k`: the frame of the prepared body of method `M`, the `k`-th
method of impl `I` of trait `T` with definition `D`, all of library `L`, at no type arguments. -/
macro "solcore_method_frame " library:ident impl:ident method:ident trait:ident defn:ident k:num :
    term =>
  `(Solcore.Prove.Determinism.method_frame (impl := $impl) (method := $method) (trait := $trait) (σ := [])
      $(part library `faultCatalog.bodies)
      (.intro (Solcore.Prove.Tactic.own_mem _
          (solcore_own_at% $(part library `own.signatures.implementations) $impl))
        (List.mem_of_getElem? (i := $k) rfl)
        (Solcore.Prove.Tactic.own_mem _ (solcore_own_at% $(part library `own.signatures.traits) $trait)) rfl
        (Solcore.Prove.Tactic.own_mem _ (solcore_own_at% $(part library `own.methods) $defn))
        rfl rfl (by decide) (fun _ _ h => nomatch h) rfl rfl rfl))

/-- `solcore_function_frame L A`: the frame of the body prepared as `A` (`solcore_prepare … as A`)
from a function of library `L`. -/
macro "solcore_function_frame " library:ident label:ident : term =>
  `(Solcore.Prove.Determinism.function_frame $(part library `faultCatalog.bodies)
      (Solcore.Prove.Eval.functionInstance?_sound
        ($(Lean.mkIdentFrom label (label.getId ++ `instance_eq)) _ (.refl _))))

end Solcore.Prove.Tactic
