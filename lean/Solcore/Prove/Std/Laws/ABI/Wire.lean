import Solcore.Prove.Std.Laws.ABI.Arguments

/-! Exact calldata at the ABI boundary. Words are big-endian and selectors occupy four bytes. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

def callBytes (selector : Word) (words : List Word) : Evm.Bytes :=
  selectorBytes selector ++ words.flatMap Evm.wordBytes

private theorem words_length (words : List Word) : (words.flatMap Evm.wordBytes).length = 32 * words.length := by
  induction words with
  | nil => rfl
  | cons _ _ ih => simp [ih, Nat.mul_add, Nat.add_comm]

@[simp] theorem callBytes_length (selector : Word) (words : List Word) :
    (callBytes selector words).length = 4 + 32 * words.length := by
  rw [callBytes, List.length_append, words_length]
  simp [selectorBytes]

theorem calldataSize_wire {s : Evm.State} {selector : Word} {words : List Word}
    (wire : s.call.calldata = callBytes selector words) :
    Evm.calldatasize s = Word.ofNatModulo (4 + 32 * words.length) := by simp [Evm.calldatasize, wire]

theorem argumentWord (s : Evm.State) (sel : Word) (before : List Word) (w : Word) (after : List Word)
    (wire : s.call.calldata = callBytes sel (before ++ w :: after)) (fits : 4 + 32 * before.length < wordModulus) :
    wordAt s (4 + 32 * before.length) = w := by
  rw [← callBytes_length sel before]
  apply wordAt_wire s (callBytes sel before) (after.flatMap Evm.wordBytes) w
  · simpa [callBytes, List.flatMap_append, List.append_assoc] using wire
  · simpa using fits

local notation "base" => calldataAt (Word.ofNatModulo 4)

@[solcore_law] theorem ArgsUint.wire {p} (ext : Sol.Std.program.Extends p) (args rdr : Value) (h : Heap) (sel v : Word)
    (wire : h.evm.call.calldata = callBytes sel [v]) :
    CallOutcome (applyFunction p ArgsUint.instantiation ArgsUint.evidence [base,args,rdr]) h (.ok (uintValue v)) h.evm := by
  have w : wordAt h.evm 4 = v := argumentWord h.evm sel [] v [] wire (by decide)
  have bound : 4 + UintDecode.shape.width ≤ (Evm.calldatasize h.evm).val := by rw [calldataSize_wire wire]; simp only [List.length_cons, List.length_nil]; decide
  simpa only [UintDecode.shape, FlatArgs.read_uint, w, decodedResult, decodedState, Option.isSome, if_true]
    using ArgsUint.law ext args rdr h bound

@[solcore_law] theorem ArgsAddressUint.wire {p} (ext : Sol.Std.program.Extends p) (args rdr : Value) (h : Heap)
    (sel addr v : Word) (wire : h.evm.call.calldata = callBytes sel [addr,v]) (clean : cleanAddress addr) :
    CallOutcome (applyFunction p ArgsAddressUint.instantiation ArgsAddressUint.evidence [base,args,rdr]) h
      (.ok (.product (addressValue addr) (uintValue v))) h.evm := by
  have a : wordAt h.evm 4 = addr := argumentWord h.evm sel [] addr [v] wire (by decide)
  have x : wordAt h.evm 36 = v := argumentWord h.evm sel [addr] v [] wire (by change 36 < wordModulus; decide)
  have bound : 4 + AddressUintDecode.shape.width ≤ (Evm.calldatasize h.evm).val := by rw [calldataSize_wire wire]; simp only [List.length_cons, List.length_nil]; decide
  have val : AddressUintDecode.shape.read h.evm 4 = some (.product (addressValue addr) (uintValue v)) := by
    rw [FlatArgs.read_pair, FlatArgs.read_address, FlatArgs.read_uint, a, if_pos (show addr.val < 2^160 from clean)]
    change some (Value.product (addressValue addr) (uintValue (wordAt h.evm 36))) = _
    rw [x]
  simpa only [val, decodedResult, decodedState, Option.isSome, if_true] using ArgsAddressUint.law ext args rdr h bound

@[solcore_law] theorem ArgsAddressAddressUint.wire {p} (ext : Sol.Std.program.Extends p) (args rdr : Value) (h : Heap)
    (sel a b v : Word) (wire : h.evm.call.calldata = callBytes sel [a,b,v]) (ca : cleanAddress a) (cb : cleanAddress b) :
    CallOutcome (applyFunction p ArgsAddressAddressUint.instantiation ArgsAddressAddressUint.evidence [base,args,rdr]) h
      (.ok (.product (addressValue a) (.product (addressValue b) (uintValue v)))) h.evm := by
  have x : wordAt h.evm 4 = a := argumentWord h.evm sel [] a [b,v] wire (by decide)
  have y : wordAt h.evm 36 = b := argumentWord h.evm sel [a] b [v] wire (by change 36 < wordModulus; decide)
  have z : wordAt h.evm 68 = v := argumentWord h.evm sel [a,b] v [] wire (by change 68 < wordModulus; decide)
  have bound : 4 + AddressAddressUintDecode.shape.width ≤ (Evm.calldatasize h.evm).val := by rw [calldataSize_wire wire]; simp only [List.length_cons, List.length_nil]; decide
  have val : AddressAddressUintDecode.shape.read h.evm 4 = some (.product (addressValue a) (.product (addressValue b) (uintValue v))) := by
    rw [FlatArgs.read_pair, FlatArgs.read_pair, FlatArgs.read_address, FlatArgs.read_address, FlatArgs.read_uint, x, if_pos (show a.val < 2^160 from ca)]
    change (Option.map (Value.product (addressValue a))
      ((if (wordAt h.evm 36).val < 2^160 then some (addressValue (wordAt h.evm 36)) else none).bind
        fun right => some (.product right (uintValue (wordAt h.evm 68))))) = _
    rw [y, z, if_pos (show b.val < 2^160 from cb)]
    rfl
  simpa only [val, decodedResult, decodedState, Option.isSome, if_true] using ArgsAddressAddressUint.law ext args rdr h bound

theorem ArgsAddress.wire {p} (ext : Sol.Std.program.Extends p) (args rdr : Value) (h : Heap) (sel addr : Word)
    (wire : h.evm.call.calldata = callBytes sel [addr]) (clean : cleanAddress addr) :
    CallOutcome (applyFunction p ArgsAddress.instantiation ArgsAddress.evidence [base,args,rdr]) h
      (.ok (addressValue addr)) h.evm := by
  have w : wordAt h.evm 4 = addr := argumentWord h.evm sel [] addr [] wire (by decide)
  have bound : 4 + AddressDecode.shape.width ≤ (Evm.calldatasize h.evm).val := by
    rw [calldataSize_wire wire]; simp only [List.length_cons, List.length_nil]; decide
  simpa only [AddressDecode.shape, FlatArgs.read_address, w, if_pos (show addr.val < 2^160 from clean),
    decodedResult, decodedState, Option.isSome, if_true] using ArgsAddress.law ext args rdr h bound

end Solcore.Prove.StdLaws

