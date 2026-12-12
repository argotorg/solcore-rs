import StdProofs.ABIGeneric
import StdProofs.ABI.Decoding
import StdProofs.ABI.Selected

/-! The dispatch codec of a method whose one parameter is the tuple `(uint256, uint256)`, which
reaches dispatch as `TupleValue<(uint256, uint256)>` through the compiler's adapter, and whose
result is `uint256`: `DispatchUintPairValue`, std's `do_exec` at that argument and result.

On the wire the tuple is static, so its calldata is two words after the selector. The nodes compose
from std's commands: `UintPairAttribs` and `UintPairDecode` for `(uint256, uint256)`, the `ABITuple`
nodes over them, and `UintPairValueAttribs` and `UintPairValueDecode` for `TupleValue`.
`ArgsUintPairValue.wire` decodes `callBytes sel [x, y]` as `TupleValue((x, y))`, and
`DispatchUintPairValue.wire` composes the decoding, the callback and the result's encoding as the
word codecs of `ABI/Selected.lean` do; `solcore_entry` uses it for such a row. -/
namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word wordModulus)

solcore_abi_attribs_pair UintAttribs UintAttribs as UintPairAttribs
solcore_abi_attribs_tuple UintPairAttribs as UintPairTuple
solcore_abi_attribs_tuple_value UintPairAttribs using UintPairTuple as UintPairValueAttribs
solcore_abi_decode_pair UintDecode UintDecode using UintAttribs as UintPairDecode
solcore_abi_decode_tuple UintPairDecode from UintPairAttribs as UintPairTupleDecode
solcore_abi_tuple_value_decode UintPairAttribs UintPairDecode as UintPairValueDecode
solcore_data UintPairValueDecode.member : TraitEvidence :=
  implEvidence Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».signature
    [UintPairAttribs.type, calldataReaderTy] [readerMember, UintPairAttribs.member, UintPairDecode.member]
/-- The wire width the truncated-calldata law checks: two words. -/
abbrev UintPairValueDecode.shape := UintPairDecode.shape

solcore_abi_dispatch UintPairValueAttribs UintPairValueDecode returning UintAttribs UintInto
  via Sol.Prelude.invokable1.signature at [UintPairValueAttribs.type, uintTy] as DispatchUintPairValue

solcore_prepare Sol.Std.std.abi_decode.definition as ArgsUintPairValue
  at [calldataBytesTy, calldataReaderTy, UintPairValueAttribs.type, UintPairValueAttribs.type]
  with evidenceDictionary [getReaderMember, UintPairValueDecode.member]

solcore_prepare Sol.Prelude.invokable1.invoke.definition as ForwardUintPairValue in Sol.Std.program
  at [UintPairValueAttribs.type, uintTy]

/-- The argument value of `TupleValue((x, y))`. -/
noncomputable abbrev uintPairValue (x y : Word) : Value := tupleValue UintPairAttribs.type (.product (uintValue x) (uintValue y))

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

/-- Two words after the selector decode as `TupleValue((x, y))`: the `ABITuple` decoder reads the
pair in place and `TupleValue`'s decoder wraps it. -/
@[solcore_law] theorem ArgsUintPairValue.wire (args rdr : Value) (h : Heap) (sel x y : Word)
    (wire : h.evm.call.calldata = callBytes sel [x, y]) :
    CallOutcome (applyFunction p ArgsUintPairValue.instantiation ArgsUintPairValue.evidence
      [calldataAt (Word.ofNatModulo 4), args, rdr]) h (.ok (uintPairValue x y)) h.evm := by
  have wx : wordAt h.evm 4 = x := argumentWord h.evm sel [] x [y] wire (by decide)
  have wy : wordAt h.evm 36 = y := argumentWord h.evm sel [x] y [] wire (by change 36 < wordModulus; decide)
  have bound : (Word.ofNatModulo 4).val + Word.zero.val + UintPairTupleDecode.shape.width ≤ (Evm.calldatasize h.evm).val := by
    rw [calldataSize_wire wire]; simp only [List.length_cons, List.length_nil]; decide
  have val : UintPairTupleDecode.shape.read h.evm ((Word.ofNatModulo 4).val + Word.zero.val)
      = some (.product (uintValue x) (uintValue y)) := by
    change UintPairTupleDecode.shape.read h.evm 4 = _
    rw [FlatArgs.read_pair, FlatArgs.read_uint, FlatArgs.read_uint, wx]
    change some (Value.product (uintValue x) (uintValue (wordAt h.evm 36))) = _
    rw [wy]
  have tuple (cells : List Cell) := UintPairTupleDecode.model ext (Word.ofNatModulo 4) Word.zero ⟨cells, h.evm⟩ bound
  simp only [val, decodedResult, decodedState, Option.isSome, if_true] at tuple
  have dec (cells : List Cell) := UintPairValueDecode.law ext (Word.ofNatModulo 4) Word.zero _ ⟨cells, h.evm⟩ h.evm tuple
  rw [applyFunction_of_instance (ArgsUintPairValue.instance_eq p ext)]
  simp only [decoderValue, calldataReader, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons,
    List.foldl_nil] at dec
  solcore_run ArgsUintPairValue [calldataAt]

theorem ForwardUintPairValue.call (fn : GlobalFunction) (x : Value) (s : Evm.State)
    (post : Except Stop Value → Heap → Prop) {saved : List Cell}
    (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x]) s post) :
    CallFrom saved (invokeBody p (ForwardUintPairValue.body p) [] [.global fn, x]) s post := by
  intro cells prior
  solcore_run ForwardUintPairValue
  solcore_obtain_call cb preserving prior as ⟨r, k, eqn, post⟩
  rw [eqn]
  cases r <;> exact ⟨_,_,rfl,post⟩

/-- The codec decodes `TupleValue((x, y))`, calls the callback on it and encodes its `uint256`
result, as `Dispatch1Unit.wire` and the other word codecs do. -/
theorem DispatchUintPairValue.wire (fn : GlobalFunction) (args rets : Value) (s : Evm.State) (sel x y : Word)
    (wire : s.call.calldata = callBytes sel [x, y]) :
    Composes p (DispatchUintPairValue.body p) DispatchUintPairValue.evidence [args, rets] fn
      [uintPairValue x y] s (uintEncoder p) := by
  intro saved post method cells prior
  have decoded (arg r : Value) (cs : List Cell) := ArgsUintPairValue.wire ext arg r ⟨cs, s⟩ sel x y wire
  have forward := ForwardUintPairValue.call ext fn _ s _ method
  have enough : Evm.calldatasize s ≥ UintPairValueAttribs.width.add (Word.ofNatModulo 4) := by
    rw [calldataSize_wire wire]
    simp only [List.length_cons, List.length_nil]
    decide
  solcore_run DispatchUintPairValue [enough, calldataAt_constructed, guardedResult, guardedState]
  solcore_obtain_call forward preserving prior as ⟨result, k, applied, next⟩
  rw [applied]
  cases next with
  | stopped stop k done => exact ⟨_,_,rfl,done⟩
  | returned value k bytes final buffer done =>
    obtain ⟨ptr, encoded, fit, finish⟩ := buffer
    rcases k with ⟨cs,t⟩
    simp only [uintEncoder] at encoded
    have len (cells : List Cell) := memoryBytes_len ext ptr ⟨cells,final⟩ fit
    have ret (cells : List Cell) := return_law ext (ptr.add (Word.ofNatModulo 32))
      (Evm.readWord final.memory ptr.val) ⟨cells,grow final (ptr.val + 32)⟩
    simp only [finish] at ret
    solcore_step DispatchUintPairValue in p
    exact ⟨_,_,⟨rfl,rfl⟩,done _⟩

end
end Solcore.Prove.StdLaws
