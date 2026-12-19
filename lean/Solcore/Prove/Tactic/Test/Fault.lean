import Solcore.Prove.Tactic.Test.Fixture

/-! Faults over the fixture: a source panic raised by calling the builtin through the prelude's
`invoke`, and a revert written by assembly, projected to `Reverts` and lifted to an entry. -/
namespace Solcore.Prove.Tactic.Test.Fault
open Fixture Frontend SourceSemantics Dynamic Eval Determinism
open Core (Word)

section
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem invoke_fault_law (code : Word) (small : code.val < 256) (h : Heap) :
    CallOutcome (invokeBody p (Invoke.body p) [] [.builtin ⟨.panic⟩, .word code]) h
      (.error (.fault (.panic (UInt8.ofNat code.val)))) h.evm := by
  solcore_run Invoke [small]

end

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem invoke_reverts (f : Value) (isPanic : f = .builtin ⟨.panic⟩)
    (code : Word) (small : code.val < 256) (s : Evm.State) :
    Reverts p (Invoke.body p) [] [f, .word code] s
      (SourceCorePanics.revertData (UInt8.ofNat code.val)).data.toList := by
  subst f
  solcore_project Invoke

theorem check_reverts (msg : Word) (s : Evm.State) :
    Reverts p (Check.body p) [] [.bool false, .word msg] s (Evm.wordBytes msg) := by
  solcore_project Check

local instance : FormAdmission := .withFaults

omit ext in
-- The function frame for `Sol.TestStd`, independent of `Sol.Std`, lifts the revert to every run.
theorem check_reverts_exact (msg : Word) (s : Evm.State) :
    EntryRevertsExact Sol.TestStd.program (Check.body Sol.TestStd.program) [] [.bool false, .word msg] s
      (Evm.wordBytes msg) :=
  Reverts.atEntryExact Sol.TestStd.faultCatalog (solcore_function_frame Sol.TestStd Check) rfl
    (check_reverts (.refl _) msg s)

#solcore_check_axioms invoke_fault_law invoke_reverts fail_law check_reverts_exact

end Solcore.Prove.Tactic.Test.Fault
