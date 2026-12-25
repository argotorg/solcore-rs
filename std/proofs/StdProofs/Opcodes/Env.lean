import StdProofs.Opcodes.Pure

/-! The environment wrappers of `std.opcodes` read the block, call, accounts and return data.
Like `gas`, `msize` reads the backend's answer at the outside cursor and advances it.
`pop` does nothing, `stop` halts the frame and `invalid` halts it with `invalid`. `callvalue`,
`calldataload` and `calldatasize` read the call (`callvalue_law`, `calldataload_law`,
`calldataSize_law`). -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

solcore_prepare Sol.Std.opcodes.caller.definition as OpCaller
solcore_prepare Sol.Std.opcodes.invalid.definition as OpInvalid
solcore_prepare Sol.Std.opcodes.address.definition as OpAddress
solcore_prepare Sol.Std.opcodes.balance.definition as OpBalance
solcore_prepare Sol.Std.opcodes.origin.definition as OpOrigin
solcore_prepare Sol.Std.opcodes.codesize.definition as OpCodesize
solcore_prepare Sol.Std.opcodes.gasprice.definition as OpGasprice
solcore_prepare Sol.Std.opcodes.extcodesize.definition as OpExtcodesize
solcore_prepare Sol.Std.opcodes.returndatasize.definition as OpReturndatasize
solcore_prepare Sol.Std.opcodes.extcodehash.definition as OpExtcodehash
solcore_prepare Sol.Std.opcodes.blockhash.definition as OpBlockhash
solcore_prepare Sol.Std.opcodes.coinbase.definition as OpCoinbase
solcore_prepare Sol.Std.opcodes.timestamp.definition as OpTimestamp
solcore_prepare Sol.Std.opcodes.number.definition as OpNumber
solcore_prepare Sol.Std.opcodes.prevrandao.definition as OpPrevrandao
solcore_prepare Sol.Std.opcodes.gaslimit.definition as OpGaslimit
solcore_prepare Sol.Std.opcodes.chainid.definition as OpChainid
solcore_prepare Sol.Std.opcodes.selfbalance.definition as OpSelfbalance
solcore_prepare Sol.Std.opcodes.basefee.definition as OpBasefee
solcore_prepare Sol.Std.opcodes.blobhash.definition as OpBlobhash
solcore_prepare Sol.Std.opcodes.blobbasefee.definition as OpBlobbasefee
solcore_prepare Sol.Std.opcodes.msize.definition as OpMsize
solcore_prepare Sol.Std.opcodes.pop.definition as OpPop
solcore_prepare Sol.Std.opcodes.stop.definition as OpStop
solcore_prepare Sol.Std.opcodes.callvalue.definition as OpCallvalue
solcore_prepare Sol.Std.opcodes.calldataload.definition as OpCalldataload
solcore_prepare Sol.Std.opcodes.calldatasize.definition as OpCalldatasize

/-- The frame after consuming one outside answer. -/
def advanced (s : Evm.State) : Evm.State := { s with outside := s.outside.advance }

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem caller_op (h : Heap) :
    CallOutcome (applyFunction p OpCaller.instantiation [] []) h
      (.ok (.word (Evm.caller h.evm))) h.evm := by
  solcore_opcode OpCaller fuel 0

@[solcore_law] theorem invalid_op (h : Heap) :
    CallOutcome (applyFunction p OpInvalid.instantiation [] []) h
      (.error (.fault (.halted .invalid))) h.evm := by
  solcore_opcode OpInvalid fuel 0 [Evm.invalid]

@[solcore_law] theorem address_op (h : Heap) :
    CallOutcome (applyFunction p OpAddress.instantiation [] []) h
      (.ok (.word (Evm.address h.evm))) h.evm := by
  solcore_opcode OpAddress fuel 0 [Evm.address]

@[solcore_law] theorem balance_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBalance.instantiation [] [.word a]) h
      (.ok (.word (Evm.balance a h.evm))) h.evm := by
  solcore_opcode OpBalance fuel 0 [Evm.balance]

@[solcore_law] theorem origin_op (h : Heap) :
    CallOutcome (applyFunction p OpOrigin.instantiation [] []) h
      (.ok (.word (Evm.origin h.evm))) h.evm := by
  solcore_opcode OpOrigin fuel 0 [Evm.origin]

@[solcore_law] theorem codesize_op (h : Heap) :
    CallOutcome (applyFunction p OpCodesize.instantiation [] []) h
      (.ok (.word (Evm.codesize h.evm))) h.evm := by
  solcore_opcode OpCodesize fuel 0 [Evm.codesize]

@[solcore_law] theorem gasprice_op (h : Heap) :
    CallOutcome (applyFunction p OpGasprice.instantiation [] []) h
      (.ok (.word (Evm.gasprice h.evm))) h.evm := by
  solcore_opcode OpGasprice fuel 0 [Evm.gasprice]

@[solcore_law] theorem extcodesize_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExtcodesize.instantiation [] [.word a]) h
      (.ok (.word (Evm.extcodesize a h.evm))) h.evm := by
  solcore_opcode OpExtcodesize fuel 0 [Evm.extcodesize]

@[solcore_law] theorem returndatasize_op (h : Heap) :
    CallOutcome (applyFunction p OpReturndatasize.instantiation [] []) h
      (.ok (.word (Evm.returndatasize h.evm))) h.evm := by
  solcore_opcode OpReturndatasize fuel 0 [Evm.returndatasize]

@[solcore_law] theorem extcodehash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExtcodehash.instantiation [] [.word a]) h
      (.ok (.word (Evm.extcodehash a h.evm))) h.evm := by
  solcore_opcode OpExtcodehash fuel 0 [Evm.extcodehash]

@[solcore_law] theorem blockhash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBlockhash.instantiation [] [.word a]) h
      (.ok (.word (Evm.blockhash a h.evm))) h.evm := by
  solcore_opcode OpBlockhash fuel 0 [Evm.blockhash]

@[solcore_law] theorem coinbase_op (h : Heap) :
    CallOutcome (applyFunction p OpCoinbase.instantiation [] []) h
      (.ok (.word (Evm.coinbase h.evm))) h.evm := by
  solcore_opcode OpCoinbase fuel 0 [Evm.coinbase]

@[solcore_law] theorem timestamp_op (h : Heap) :
    CallOutcome (applyFunction p OpTimestamp.instantiation [] []) h
      (.ok (.word (Evm.timestamp h.evm))) h.evm := by
  solcore_opcode OpTimestamp fuel 0 [Evm.timestamp]

@[solcore_law] theorem number_op (h : Heap) :
    CallOutcome (applyFunction p OpNumber.instantiation [] []) h
      (.ok (.word (Evm.number h.evm))) h.evm := by
  solcore_opcode OpNumber fuel 0 [Evm.number]

@[solcore_law] theorem prevrandao_op (h : Heap) :
    CallOutcome (applyFunction p OpPrevrandao.instantiation [] []) h
      (.ok (.word (Evm.prevrandao h.evm))) h.evm := by
  solcore_opcode OpPrevrandao fuel 0 [Evm.prevrandao]

@[solcore_law] theorem gaslimit_op (h : Heap) :
    CallOutcome (applyFunction p OpGaslimit.instantiation [] []) h
      (.ok (.word (Evm.gaslimit h.evm))) h.evm := by
  solcore_opcode OpGaslimit fuel 0 [Evm.gaslimit]

@[solcore_law] theorem chainid_op (h : Heap) :
    CallOutcome (applyFunction p OpChainid.instantiation [] []) h
      (.ok (.word (Evm.chainid h.evm))) h.evm := by
  solcore_opcode OpChainid fuel 0 [Evm.chainid]

@[solcore_law] theorem selfbalance_op (h : Heap) :
    CallOutcome (applyFunction p OpSelfbalance.instantiation [] []) h
      (.ok (.word (Evm.selfbalance h.evm))) h.evm := by
  solcore_opcode OpSelfbalance fuel 0 [Evm.selfbalance]

@[solcore_law] theorem basefee_op (h : Heap) :
    CallOutcome (applyFunction p OpBasefee.instantiation [] []) h
      (.ok (.word (Evm.basefee h.evm))) h.evm := by
  solcore_opcode OpBasefee fuel 0 [Evm.basefee]

@[solcore_law] theorem blobhash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBlobhash.instantiation [] [.word a]) h
      (.ok (.word (Evm.blobhash a h.evm))) h.evm := by
  solcore_opcode OpBlobhash fuel 0 [Evm.blobhash]

@[solcore_law] theorem blobbasefee_op (h : Heap) :
    CallOutcome (applyFunction p OpBlobbasefee.instantiation [] []) h
      (.ok (.word (Evm.blobbasefee h.evm))) h.evm := by
  solcore_opcode OpBlobbasefee fuel 0 [Evm.blobbasefee]

@[solcore_law] theorem msize_op (h : Heap) :
    CallOutcome (applyFunction p OpMsize.instantiation [] []) h
      (.ok (.word (h.evm.outside.msizeAt h.evm.outside.cursor))) (advanced h.evm) := by
  solcore_opcode OpMsize fuel 0 [advanced]

@[solcore_law] theorem pop_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpPop.instantiation [] [.word a]) h (.ok .unit) h.evm := by
  solcore_opcode OpPop fuel 0 [Evm.pop]

@[solcore_law] theorem stop_op (h : Heap) :
    CallOutcome (applyFunction p OpStop.instantiation [] []) h
      (.error (.fault (.halted .stop))) h.evm := by
  solcore_opcode OpStop fuel 0 [Evm.stop]

@[solcore_law] theorem callvalue_law (h : Heap) : CallOutcome (applyFunction p OpCallvalue.instantiation [] []) h
    (.ok (.word (Evm.callvalue h.evm))) h.evm := by solcore_opcode OpCallvalue fuel 0

@[solcore_law] theorem calldataload_law (ptr : Word) (h : Heap) :
    CallOutcome (applyFunction p OpCalldataload.instantiation [] [.word ptr]) h
      (.ok (.word (Evm.calldataload ptr h.evm))) h.evm := by solcore_opcode OpCalldataload fuel 0

@[solcore_law] theorem calldataSize_law (h : Heap) :
    CallOutcome (applyFunction p OpCalldatasize.instantiation [] []) h
      (.ok (.word (Evm.calldatasize h.evm))) h.evm := by solcore_opcode OpCalldatasize fuel 0
end

end Solcore.Prove.StdLaws
