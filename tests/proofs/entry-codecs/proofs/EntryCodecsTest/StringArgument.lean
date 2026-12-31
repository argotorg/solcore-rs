import StdProofs
import Sol.Main

/-! `Measured.measure(a, b)` of `src/main.sol` takes a `memory<string>` and returns two words: `a`
and the string's length. Its entry theorem takes the canonical calldata, the string's bytes `bs`
and the room that decoding and the two result words need from the largest entry pointer. It
states the bytes of the two words in order and takes no `outputSpace`. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)

solcore_prepare Sol.Main.main.Measured.contract["measure"] as RunMeasure

/-- The length word of the string at `b`. -/
abbrev lenAt (s : Evm.State) (b : Word) : Word := Evm.readWord s.memory b.val

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem measure_returns (a b : Word) (s : Evm.State) (room : b.val + 32 ≤ wordModulus) :
    Returns p (RunMeasure.body p) [] [uintValue a, RepMemoryString.encode b] s
      (.product (uintValue a) (uintValue (lenAt s b))) (grow s (b.val + 32)) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run RunMeasure [uint_constructed, room]

/-- `measure` with the string's bytes `bs` at `b` (`HoldsBytes`): the form a dynamic row's entry
takes, the pointer and the bytes as decoding leaves them. -/
theorem measure_returns_bytes (a : Word) (bs : Evm.Bytes) (b : Word) (s : Evm.State)
    (holds : HoldsBytes s.memory b.val bs) (room : b.val + 32 ≤ wordModulus) :
    Returns p (RunMeasure.body p) [] [uintValue a, RepMemoryString.encode b] s
      (.product (uintValue a) (uintValue (Word.ofNatModulo bs.length))) (grow s (b.val + 32)) := by
  have len : lenAt s b = Word.ofNatModulo bs.length := holds.1
  rw [← len]
  exact measure_returns ext a b s room

theorem measure_call (a : Word) (bs : Evm.Bytes) (b : Word) (h : Heap)
    (holds : HoldsBytes h.evm.memory b.val bs) (room : b.val + 32 ≤ wordModulus) :
    CallOutcome (applyFunction p RunMeasure.instantiation [] [uintValue a, RepMemoryString.encode b]) h
      (.ok (.product (uintValue a) (uintValue (Word.ofNatModulo bs.length)))) (grow h.evm (b.val + 32)) := by
  have len : lenAt h.evm b = Word.ofNatModulo bs.length := holds.1
  rw [← len]
  solcore_run RunMeasure [uint_constructed, room]

end

solcore_prepare_entry Sol.Main.main.Measured.contract as MeasuredEntry

solcore_entry_frame measure_returns_bytes using measure_call
solcore_entry MeasuredEntry["measure"] using measure_returns_bytes as measure_entry

/-- A call of `measure(a, b)` with no value, its calldata the canonical encoding of `a` and the
string's bytes `bs`, returns the bytes of `a` and of the string's length. -/
example (a : Word) (bs : Evm.Bytes) (s : Evm.State)
    (wire : s.call.calldata = canonicalCall MeasuredEntry.Methods.measure.word
      (.pair (.uint a) (.bytesLike (.constructor (.builtin .string)) bs)))
    (zero : Evm.callvalue s = Word.zero) (short : s.call.calldata.length < wordModulus)
    (room : entryPtrMax + (32 + 32 * Evm.StringMemory.slots bs) + 96 ≤ wordModulus) :
    EntryOutputs Sol.Main.program (MeasuredEntry.Runtime.body Sol.Main.program) [] [] s
      (Evm.wordBytes a ++ Evm.wordBytes (Word.ofNatModulo bs.length))
      (MeasuredEntry.Methods.measure.Codec.Output.final (a, Word.ofNatModulo bs.length)
        (grow (MeasuredEntry.Methods.measure.Codec.Decode.read (entryMemory s) (Word.ofNatModulo 4) Word.zero).2
          ((freePtr (entryMemory s)).val + 32))) :=
  measure_entry a bs s wire zero short (by simpa only [Arg.alloc, Nat.zero_add] using room)

end EntryCodecsTest
