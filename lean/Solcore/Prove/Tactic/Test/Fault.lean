import Solcore.Prove.Tactic.Test.Fixture

/-! Faults over the fixture: a source panic raised by calling the builtin through the prelude's
`invoke`, and a revert written by assembly, projected to `Reverts` and lifted to an entry. -/
namespace Solcore.Prove.Tactic.Test.Fault
open Fixture Frontend SourceSemantics Dynamic Eval Determinism
open Core (Word)

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem invoke_reverts (f : Value) (isPanic : f = .builtin ⟨.panic⟩)
    (code : Word) (small : code.val < 256) (s : Evm.State) :
    Reverts p (Invoke.body p) [] [f, .word code] s
      (SourceCorePanics.revertData (UInt8.ofNat code.val)).data.toList := by
  subst f
  solcore_result Invoke

theorem check_reverts (msg : Word) (s : Evm.State) :
    Reverts p (Check.body p) [] [.bool false, .word msg] s (Evm.wordBytes msg) := by
  solcore_result Check

local instance : FormAdmission := .withFaults

omit ext in
-- The function frame of a library other than the shipped std lifts the revert to every run.
theorem check_reverts_exact (msg : Word) (s : Evm.State) :
    EntryRevertsExact Sol.TestStd.program (Check.body Sol.TestStd.program) [] [.bool false, .word msg] s
      (Evm.wordBytes msg) :=
  Reverts.atEntryExact Sol.TestStd.faultCatalog (solcore_function_frame Sol.TestStd Check) rfl
    (check_reverts (.refl _) msg s)

#print axioms invoke_fault_law
#print axioms invoke_reverts
#print axioms fail_law
#print axioms check_reverts_exact

end Solcore.Prove.Tactic.Test.Fault
