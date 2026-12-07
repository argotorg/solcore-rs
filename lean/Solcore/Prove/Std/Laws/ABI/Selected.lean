import Solcore.Prove.Std.Laws.ABI.Compose
import Solcore.Prove.Std.Laws.ABI.Callback
import Solcore.Prove.Std.Laws.ABI.Truncated
import Solcore.Prove.Std.Laws.ABI.Wire
import Solcore.Prove.Std.Laws.ABI.CheckedCall
import Solcore.Prove.Std.Laws.ABI.MemoryGuard

/-! The four global callback codecs used by the public runtime entry. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word)

/-- Supply the dispatch certificate's header and representable-length premises from the same wire as the decoder. -/
theorem staticWire_header {s : Evm.State} {sel : Word} {words : List Word}
    (wire : s.call.calldata = callBytes sel words) : s.call.calldata.take 4 = selectorBytes sel := by
  have size : (selectorBytes sel).length = 4 := by simp [selectorBytes]
  rw [wire, callBytes, ← size, List.take_left]

theorem staticWire_fits {s : Evm.State} {sel : Word} {words : List Word}
    (wire : s.call.calldata = callBytes sel words) (arity : words.length ≤ 3) : s.call.calldata.length < Core.wordModulus := by
  rw [wire, callBytes_length]
  have bound : 100 < Core.wordModulus := by decide
  omega

-- Evaluate the selected body through its actual invocation, then resume at the witnessed heap.
local macro "finish_dispatch " D:ident " at " p:ident s:ident width:term:arg
    wire:ident encoder:ident " using " forward:ident ext:ident prior:ident : tactic =>
  `(tactic|
    (have enough : Evm.calldatasize $s ≥ ($width).add (Word.ofNatModulo 4) := by
       rw [calldataSize_wire $wire]
       simp only [List.length_cons, List.length_nil]
       decide
     solcore_run $D:ident [enough, calldataAt_constructed]
     solcore_obtain_call $forward preserving $prior as result k applied next
     rw [applied]
     cases next with
     | stopped stop k done => exact ⟨_,_,rfl,done⟩
     | returned value k bytes final buffer done =>
       obtain ⟨ptr, encoded, fit, finish⟩ := buffer
       rcases k with ⟨cs,t⟩
       simp only [$encoder:term] at encoded
       have len (cells : List Cell) := memoryBytes_len $ext ptr ⟨cells,final⟩ fit
       have ret (cells : List Cell) := return_law $ext (ptr.add (Word.ofNatModulo 32)) (Evm.readWord final.memory ptr.val)
         ⟨cells,grow final (ptr.val + 32)⟩
       simp only [finish] at ret
       solcore_step $D at $p
       exact ⟨_,_,⟨rfl,rfl⟩,done _⟩))

/-- Use the selected body's terminal equation at the direct call made by ExecMethod. -/
theorem framedDispatch {p inst body dict fn s why t} (resolve : functionInstance? p inst = some body)
    (k : ∀ a b, Framed (invokeBody p body dict [a,b,fn]) s (.error (.fault why)) t) :
    ∀ a b cs, CallOutcome (applyFunction p inst dict [a,b,fn]) ⟨cs,s⟩ (.error (.fault why)) t := by
  intro a b cs
  rw [applyFunction_of_instance resolve]
  exact k a b cs

variable {p : Program} (ext : Sol.Std.program.Extends p) (fn : GlobalFunction) (args rets : Value) (s : Evm.State)
include ext

theorem Dispatch0Uint.wire (sel : Word) (wire : s.call.calldata = callBytes sel []) :
    Composes p (Dispatch0Uint.body p) Dispatch0Uint.evidence [args,rets] fn [] s (uintEncoder p) := by
  intro saved post method cells prior
  have forward := Forward0.call ext fn s _ method
  finish_dispatch Dispatch0Uint at p s UnitHead.width wire uintEncoder using forward ext prior

theorem Dispatch1Unit.wire (sel v : Word) (wire : s.call.calldata = callBytes sel [v]) :
    Composes p (Dispatch1Unit.body p) Dispatch1Unit.evidence [args,rets] fn [uintValue v] s (unitEncoder p) := by
  intro saved post method cells prior
  have decoded (arg r : Value) (cs : List Cell) := ArgsUint.wire ext arg r ⟨cs,s⟩ sel v wire
  have forward := Forward1.call ext fn _ s _ method
  finish_dispatch Dispatch1Unit at p s UintHead.width wire unitEncoder using forward ext prior

theorem Dispatch2Bool.wire (sel a v : Word) (wire : s.call.calldata = callBytes sel [a,v]) (ca : cleanAddress a) :
    Composes p (Dispatch2Bool.body p) Dispatch2Bool.evidence [args,rets] fn [addressValue a, uintValue v] s (boolEncoder p) := by
  intro saved post method cells prior
  have decoded (arg r : Value) (cs : List Cell) := ArgsAddressUint.wire ext arg r ⟨cs,s⟩ sel a v wire ca
  have forward := Forward2.call ext fn _ _ s _ method
  finish_dispatch Dispatch2Bool at p s AddressUintHead.width wire boolEncoder using forward ext prior

theorem Dispatch3Bool.wire (sel a b v : Word) (wire : s.call.calldata = callBytes sel [a,b,v]) (ca : cleanAddress a) (cb : cleanAddress b) :
    Composes p (Dispatch3Bool.body p) Dispatch3Bool.evidence [args,rets] fn [addressValue a, addressValue b, uintValue v] s (boolEncoder p) := by
  intro saved post method cells prior
  have decoded (arg r : Value) (cs : List Cell) := ArgsAddressAddressUint.wire ext arg r ⟨cs,s⟩ sel a b v wire ca cb
  have forward := Forward3.call ext fn _ _ _ s _ method
  finish_dispatch Dispatch3Bool at p s AddressAddressUintHead.width wire boolEncoder using forward ext prior

theorem Dispatch0Address.wire (sel : Word) (wire : s.call.calldata = callBytes sel []) :
    Composes p (Dispatch0Address.body p) Dispatch0Address.evidence [args,rets] fn [] s (addressEncoder p) := by
  intro saved post method cells prior
  have forward := Forward0Address.call ext fn s _ method
  finish_dispatch Dispatch0Address at p s UnitHead.width wire addressEncoder using forward ext prior

theorem DispatchAddressUnit.wire (sel v : Word) (wire : s.call.calldata = callBytes sel [v]) (clean : cleanAddress v) :
    Composes p (DispatchAddressUnit.body p) DispatchAddressUnit.evidence [args,rets] fn [addressValue v] s (unitEncoder p) := by
  intro saved post method cells prior
  have decoded (arg r : Value) (cs : List Cell) := ArgsAddress.wire ext arg r ⟨cs,s⟩ sel v wire clean
  have forward := ForwardAddressUnit.call ext fn _ s _ method
  finish_dispatch DispatchAddressUnit at p s AddressHead.width wire unitEncoder using forward ext prior

end Solcore.Prove.StdLaws

