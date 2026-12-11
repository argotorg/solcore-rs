import StdProofs.Comparison

/-! The pure and environment wrappers of `std.opcodes`: `addmod`, `mulmod`, `exp`, `lt`, `xor`,
`byte` and `clz` give their `Word` function; `address` to `msize` read the EVM model's state
(the block, the call, the accounts, the return data and active memory); `pop` does nothing and
`stop` halts the frame. -/

namespace Solcore.Prove.StdLaws
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Std.opcodes.addmod.definition as OpAddmod
solcore_prepare Sol.Std.opcodes.mulmod.definition as OpMulmod
solcore_prepare Sol.Std.opcodes.exp.definition as OpExp
solcore_prepare Sol.Std.opcodes.lt.definition as OpLt
solcore_prepare Sol.Std.opcodes.xor.definition as OpXor
solcore_prepare Sol.Std.opcodes.byte.definition as OpByte
solcore_prepare Sol.Std.opcodes.clz.definition as OpClz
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

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem addmod_op (a b c : Word) (h : Heap) :
    CallOutcome (applyFunction p OpAddmod.instantiation [] [.word a, .word b, .word c]) h
      (.ok (.word (a.addMod b c))) h.evm := by
  solcore_opcode OpAddmod at 0 [Evm.addmod]

@[solcore_law] theorem mulmod_op (a b c : Word) (h : Heap) :
    CallOutcome (applyFunction p OpMulmod.instantiation [] [.word a, .word b, .word c]) h
      (.ok (.word (a.mulMod b c))) h.evm := by
  solcore_opcode OpMulmod at 0 [Evm.mulmod]

@[solcore_law] theorem exp_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExp.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.pow b))) h.evm := by
  solcore_opcode OpExp at 0 [Evm.exp]

@[solcore_law] theorem lt_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpLt.instantiation [] [.word a, .word b]) h
      (.ok (.word (flagWord (decide (a < b))))) h.evm := by
  solcore_opcode OpLt at 0 [Evm.lt]

@[solcore_law] theorem xor_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpXor.instantiation [] [.word a, .word b]) h
      (.ok (.word (a.bitXor b))) h.evm := by
  solcore_opcode OpXor at 0 [Evm.xor]

@[solcore_law] theorem byte_op (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p OpByte.instantiation [] [.word a, .word b]) h
      (.ok (.word (Word.byteAt a b))) h.evm := by
  solcore_opcode OpByte at 0 [Evm.byte]

@[solcore_law] theorem clz_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpClz.instantiation [] [.word a]) h
      (.ok (.word a.clz)) h.evm := by
  solcore_opcode OpClz at 0 [Evm.clz]

@[solcore_law] theorem address_op (h : Heap) :
    CallOutcome (applyFunction p OpAddress.instantiation [] []) h
      (.ok (.word (Evm.address h.evm))) h.evm := by
  solcore_opcode OpAddress at 0 [Evm.address]

@[solcore_law] theorem balance_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBalance.instantiation [] [.word a]) h
      (.ok (.word (Evm.balance a h.evm))) h.evm := by
  solcore_opcode OpBalance at 0 [Evm.balance]

@[solcore_law] theorem origin_op (h : Heap) :
    CallOutcome (applyFunction p OpOrigin.instantiation [] []) h
      (.ok (.word (Evm.origin h.evm))) h.evm := by
  solcore_opcode OpOrigin at 0 [Evm.origin]

@[solcore_law] theorem codesize_op (h : Heap) :
    CallOutcome (applyFunction p OpCodesize.instantiation [] []) h
      (.ok (.word (Evm.codesize h.evm))) h.evm := by
  solcore_opcode OpCodesize at 0 [Evm.codesize]

@[solcore_law] theorem gasprice_op (h : Heap) :
    CallOutcome (applyFunction p OpGasprice.instantiation [] []) h
      (.ok (.word (Evm.gasprice h.evm))) h.evm := by
  solcore_opcode OpGasprice at 0 [Evm.gasprice]

@[solcore_law] theorem extcodesize_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExtcodesize.instantiation [] [.word a]) h
      (.ok (.word (Evm.extcodesize a h.evm))) h.evm := by
  solcore_opcode OpExtcodesize at 0 [Evm.extcodesize]

@[solcore_law] theorem returndatasize_op (h : Heap) :
    CallOutcome (applyFunction p OpReturndatasize.instantiation [] []) h
      (.ok (.word (Evm.returndatasize h.evm))) h.evm := by
  solcore_opcode OpReturndatasize at 0 [Evm.returndatasize]

@[solcore_law] theorem extcodehash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpExtcodehash.instantiation [] [.word a]) h
      (.ok (.word (Evm.extcodehash a h.evm))) h.evm := by
  solcore_opcode OpExtcodehash at 0 [Evm.extcodehash]

@[solcore_law] theorem blockhash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBlockhash.instantiation [] [.word a]) h
      (.ok (.word (Evm.blockhash a h.evm))) h.evm := by
  solcore_opcode OpBlockhash at 0 [Evm.blockhash]

@[solcore_law] theorem coinbase_op (h : Heap) :
    CallOutcome (applyFunction p OpCoinbase.instantiation [] []) h
      (.ok (.word (Evm.coinbase h.evm))) h.evm := by
  solcore_opcode OpCoinbase at 0 [Evm.coinbase]

@[solcore_law] theorem timestamp_op (h : Heap) :
    CallOutcome (applyFunction p OpTimestamp.instantiation [] []) h
      (.ok (.word (Evm.timestamp h.evm))) h.evm := by
  solcore_opcode OpTimestamp at 0 [Evm.timestamp]

@[solcore_law] theorem number_op (h : Heap) :
    CallOutcome (applyFunction p OpNumber.instantiation [] []) h
      (.ok (.word (Evm.number h.evm))) h.evm := by
  solcore_opcode OpNumber at 0 [Evm.number]

@[solcore_law] theorem prevrandao_op (h : Heap) :
    CallOutcome (applyFunction p OpPrevrandao.instantiation [] []) h
      (.ok (.word (Evm.prevrandao h.evm))) h.evm := by
  solcore_opcode OpPrevrandao at 0 [Evm.prevrandao]

@[solcore_law] theorem gaslimit_op (h : Heap) :
    CallOutcome (applyFunction p OpGaslimit.instantiation [] []) h
      (.ok (.word (Evm.gaslimit h.evm))) h.evm := by
  solcore_opcode OpGaslimit at 0 [Evm.gaslimit]

@[solcore_law] theorem chainid_op (h : Heap) :
    CallOutcome (applyFunction p OpChainid.instantiation [] []) h
      (.ok (.word (Evm.chainid h.evm))) h.evm := by
  solcore_opcode OpChainid at 0 [Evm.chainid]

@[solcore_law] theorem selfbalance_op (h : Heap) :
    CallOutcome (applyFunction p OpSelfbalance.instantiation [] []) h
      (.ok (.word (Evm.selfbalance h.evm))) h.evm := by
  solcore_opcode OpSelfbalance at 0 [Evm.selfbalance]

@[solcore_law] theorem basefee_op (h : Heap) :
    CallOutcome (applyFunction p OpBasefee.instantiation [] []) h
      (.ok (.word (Evm.basefee h.evm))) h.evm := by
  solcore_opcode OpBasefee at 0 [Evm.basefee]

@[solcore_law] theorem blobhash_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpBlobhash.instantiation [] [.word a]) h
      (.ok (.word (Evm.blobhash a h.evm))) h.evm := by
  solcore_opcode OpBlobhash at 0 [Evm.blobhash]

@[solcore_law] theorem blobbasefee_op (h : Heap) :
    CallOutcome (applyFunction p OpBlobbasefee.instantiation [] []) h
      (.ok (.word (Evm.blobbasefee h.evm))) h.evm := by
  solcore_opcode OpBlobbasefee at 0 [Evm.blobbasefee]

@[solcore_law] theorem msize_op (h : Heap) :
    CallOutcome (applyFunction p OpMsize.instantiation [] []) h
      (.ok (.word (Evm.msize h.evm))) h.evm := by
  solcore_opcode OpMsize at 0 [Evm.msize]

@[solcore_law] theorem pop_op (a : Word) (h : Heap) :
    CallOutcome (applyFunction p OpPop.instantiation [] [.word a]) h (.ok .unit) h.evm := by
  solcore_opcode OpPop at 0 [Evm.pop]

@[solcore_law] theorem stop_op (h : Heap) :
    CallOutcome (applyFunction p OpStop.instantiation [] []) h
      (.error (.fault (.halted .stop))) h.evm := by
  solcore_opcode OpStop at 0 [Evm.stop]
end

end Solcore.Prove.StdLaws
