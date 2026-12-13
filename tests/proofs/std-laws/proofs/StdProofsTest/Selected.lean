import StdProofs.ABI.Selected
import StdProofsTest.CodecRows

/-! A row's codec (`Entry/Codec`), at the `approve` and `transferFrom` rows of `codecs.sol` (`CodecRows`): a
callback's output, and the call-value, truncated and dirty-address reverts (moved from solcore-lean's
`Tactic/Test/Selected.lean`). -/

namespace Solcore.Prove.StdProofsTest.Selected
open StdLaws Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

-- A callback can replace the free pointer and the output region. Only its final pointer bounds are used.
example (fn : GlobalFunction) (s modified : Evm.State) (args rets : Value) (sel a v : Word)
    (wire : s.call.calldata = callBytes sel [a,v]) (clean : AddressClean a) (body : BodyInstance)
    (resolve : functionInstance? p fn.instantiation = some body)
    (method : Returns p body fn.evidence [addressValue a,uintValue v] s (.bool false) modified)
    (pointer : freePtr modified = Word.ofNatModulo 256) :
    OutputsBytes (invokeBody p (CodecRows.Codecs.Methods.approve.Codec.body p) CodecRows.Codecs.Methods.approve.Codec.evidence [args,rets,.global fn])
      s (Evm.wordBytes Word.zero) (wordEncoded modified Word.zero) := by
  apply (CodecRows.Codecs.Methods.approve.Codec.wire ext fn args rets s sel a v wire clean).outputs resolve method
  apply boolBuffer ext false
  unfold OutputSpace
  rw [pointer]
  decide

-- Checking call value takes priority even when the selected head would be too short.
example (a r nonpayable fn : Value) (s : Evm.State) (paid : Evm.callvalue s ≠ Word.zero) :
    CallWitness (afterNonpayable p nonpayable
      (applyFunction p CodecRows.Codecs.Methods.transferFrom.Codec.instantiation CodecRows.Codecs.Methods.transferFrom.Codec.evidence [a,r,fn])) s
      (fun result k => result = selectorFault nonpayableSelector ∧ k.evm = selectorState nonpayableSelector s) :=
  afterNonpayable_revert ext _ _ paid

example (a r fn : Value) (s : Evm.State) (short : (Evm.calldatasize s).val < 4 + CodecRows.Codecs.Methods.approve.Codec.Decode.shape.width) :
    Reverts p (CodecRows.Codecs.Methods.approve.Codec.body p) CodecRows.Codecs.Methods.approve.Codec.evidence [a,r,fn] s (selectorBytes truncatedSelector) :=
  selectorReverts (CodecRows.Codecs.Methods.approve.Codec.instance_eq p ext) truncatedSelector
    (fun cs => CodecRows.Codecs.Methods.approve.Codec.truncated ext a r fn ⟨cs,s⟩ short)

example (a r fn : Value) (s : Evm.State) (bound : 4 + CodecRows.Codecs.Methods.transferFrom.Codec.Decode.shape.width ≤ (Evm.calldatasize s).val)
    (dirty : CodecRows.Codecs.Methods.transferFrom.Codec.Decode.shape.read s 4 = none) :
    Reverts p (CodecRows.Codecs.Methods.transferFrom.Codec.body p) CodecRows.Codecs.Methods.transferFrom.Codec.evidence [a,r,fn] s (selectorBytes dirtyAddressSelector) :=
  selectorReverts (CodecRows.Codecs.Methods.transferFrom.Codec.instance_eq p ext) dirtyAddressSelector
    (fun cs => CodecRows.Codecs.Methods.transferFrom.Codec.dirty ext a r fn ⟨cs,s⟩ bound dirty)

end Solcore.Prove.StdProofsTest.Selected

