import Solcore.Prove.Tactic.Test.Fixture

/-! The fixture as a whole: it loads without the pinned std fixture or an application, and its laws
cover a loop, integer arguments, the builtin `fromInteger` path and callbacks. -/
namespace Solcore.Prove.Tactic.Test.Library
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Lean Elab Command
open Core (Word)

run_cmd
  for name in [`Sol.Main.program, `Sol.Std.program] do
    if (← getEnv).contains name then
      throwError "importing the fixture also loaded {name}"

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem int8_fromInteger_returns (n : Int) (s : Evm.State) (lo : -128 ≤ n) (hi : n ≤ 127) :
    Returns p (Int8FromInteger.body p) [] [.integer n] s (wrapped Sol.TestStd.std.int8.id (Word.ofIntModulo n)) s := by
  solcore_result Int8FromInteger

theorem int8_fromInteger_reverts (n : Int) (s : Evm.State) (out : n < -128 ∨ 127 < n) :
    Reverts p (Int8FromInteger.body p) [] [.integer n] s (Evm.wordBytes (Word.ofNatModulo 0x11)) := by
  solcore_result Int8FromInteger

omit ext in
/-- Ordinary dispatch requires a declared trait. The source judgment for literals is
`FromIntegerMethodSelected`, which supplies this builtin method's body directly. -/
theorem int8_fromInteger_entry (p : Program) :
    methodEntry? p Sol.TestStd.std.«impl#Int<int8>».signature.head
      Sol.TestStd.std.«impl#Int<int8>».id "fromInteger" = none := rfl

-- A callback's own `Returns` or `Reverts`, carried through the forwarding call.
theorem forward_returns (fn : GlobalFunction) (body : BodyInstance) (x v : Word) (s t : Evm.State)
    (resolve : functionInstance? p fn.instantiation = some body)
    (spec : Returns p body fn.evidence [.word x] s (.word v) t) :
    CallWitness (invokeBody p (InvokeWord.body p) [] [.global fn, .word x]) s
      (fun r k => r = .ok (.word v) ∧ k.evm = t) :=
  (InvokeWord.call ext fn (.word x) s _ ((Returns.callback resolve spec).fromPrefix [])).all

theorem forward_reverts (fn : GlobalFunction) (body : BodyInstance) (x : Word) (s : Evm.State)
    (bs : Evm.Bytes) (resolve : functionInstance? p fn.instantiation = some body)
    (spec : Reverts p body fn.evidence [.word x] s bs) :
    Reverts p (InvokeWord.body p) [] [.global fn, .word x] s bs :=
  CallWitness.reverts (InvokeWord.call ext fn (.word x) s _ ((Reverts.callback resolve spec).fromPrefix [])).all

#print axioms clear_law
#print axioms both_law
#print axioms checked_law
#print axioms checked_overflow
#print axioms int8_fromInteger_returns
#print axioms int8_fromInteger_reverts
#print axioms int8_fromInteger_entry
#print axioms relay_law
#print axioms relay_fault
#print axioms forward_returns
#print axioms forward_reverts

end Solcore.Prove.Tactic.Test.Library
