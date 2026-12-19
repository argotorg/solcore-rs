import Solcore.Prove.Tactic.Test.Fixture

/-! The fixture as a whole: it loads without the pinned std fixture or an application, and its laws
cover a loop, integer arguments, the builtin `fromInteger` path and callbacks. -/
namespace Solcore.Prove.Tactic.Test.Library
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval Lean Elab Command
open Core (Word)

section
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem checked_law (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

@[solcore_law] theorem checked_overflow (n lo hi : Int) (h : Heap) (out : n < lo ∨ hi < n) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  by_cases below : n < lo
  · solcore_run Checked [below]
  · solcore_run Checked [below, out.resolve_left below]

@[solcore_law] theorem int8_fromInteger_law (n : Int) (h : Heap) (lo : -128 ≤ n) (hi : n ≤ 127) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [lo, hi, nominalWord]

@[solcore_law] theorem int8_fromInteger_overflow (n : Int) (h : Heap) (out : n < -128 ∨ 127 < n) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run Int8FromInteger [out]

@[solcore_law] theorem invokeWord_law (fn : GlobalFunction) (x v : Word) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.ok (.word v)) (effect h.evm)) (h : Heap) :
    CallOutcome (invokeBody p (InvokeWord.body p) [] [.global fn, .word x]) h (.ok (.word v)) (effect h.evm) := by
  solcore_run InvokeWord

@[solcore_law] theorem invokeWord_fault (fn : GlobalFunction) (x : Word) (reason : SemanticFault)
    (effect : Evm.State → Evm.State) (callback : ∀ h : Heap, CallOutcome
      (applyFunction p fn.instantiation fn.evidence [.word x]) h (.error (.fault reason)) (effect h.evm)) (h : Heap) :
    CallOutcome (invokeBody p (InvokeWord.body p) [] [.global fn, .word x]) h (.error (.fault reason)) (effect h.evm) := by
  solcore_run InvokeWord

/-- The callback's result passes through in whatever state the callback leaves. -/
theorem relay_law (fn : GlobalFunction) (x v : Word) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.ok (.word v)) (effect h.evm)) (h : Heap) :
    CallOutcome (applyFunction p Relay.instantiation Relay.evidence [.global fn, .word x]) h
      (.ok (.word v)) (effect h.evm) := by
  have invoked := invokeWord_law ext fn x v effect callback
  solcore_run Relay

theorem relay_fault (fn : GlobalFunction) (x : Word) (reason : SemanticFault) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.error (.fault reason)) (effect h.evm)) (h : Heap) :
    CallOutcome (applyFunction p Relay.instantiation Relay.evidence [.global fn, .word x]) h
      (.error (.fault reason)) (effect h.evm) := by
  have invoked := invokeWord_fault ext fn x reason effect callback
  solcore_run Relay

/-- The forwarding call keeps any postcondition the callback meets from the caller's cells on. -/
theorem InvokeWord.call (fn : GlobalFunction) (x : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x]) s post) :
    CallFrom saved (invokeBody p (InvokeWord.body p) [] [.global fn, x]) s post := by
  intro cells prior
  solcore_run InvokeWord
  solcore_obtain_call cb preserving prior as ⟨r, k, eqn, post⟩
  rw [eqn]
  cases r <;> exact ⟨_, _, rfl, post⟩

end

run_cmd
  for name in [`Sol.Main.program, `Sol.Std.program] do
    if (← getEnv).contains name then
      throwError "importing the fixture also loaded {name}"

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

theorem int8_fromInteger_returns (n : Int) (s : Evm.State) (lo : -128 ≤ n) (hi : n ≤ 127) :
    Returns p (Int8FromInteger.body p) [] [.integer n] s (nominalWord Sol.TestStd.std.int8.id (Word.ofIntModulo n)) s := by
  solcore_project Int8FromInteger

theorem int8_fromInteger_reverts (n : Int) (s : Evm.State) (out : n < -128 ∨ 127 < n) :
    Reverts p (Int8FromInteger.body p) [] [.integer n] s (Evm.wordBytes (Word.ofNatModulo 0x11)) := by
  solcore_project Int8FromInteger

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

#solcore_check_axioms checked_law checked_overflow int8_fromInteger_returns int8_fromInteger_reverts
  int8_fromInteger_entry relay_law relay_fault forward_returns forward_reverts

end Solcore.Prove.Tactic.Test.Library
