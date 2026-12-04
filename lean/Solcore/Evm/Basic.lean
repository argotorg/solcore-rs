import Solcore.Evm.State

/-! Names, Yul stack signatures and execution outcomes for one call frame. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word)

/-- Includes the three object-level builtins recognized by the Yul evaluator. -/
inductive Opcode where
  | add
  | addmod
  | and
  | byte
  | clz
  | div
  | eq
  | exp
  | gt
  | iszero
  | lt
  | mod
  | mul
  | mulmod
  | not
  | or
  | sar
  | sdiv
  | sgt
  | shl
  | shr
  | signextend
  | slt
  | smod
  | sub
  | xor
  | pop
  | address
  | balance
  | basefee
  | blobbasefee
  | blobhash
  | blockhash
  | caller
  | callvalue
  | calldataload
  | calldatasize
  | chainid
  | codesize
  | coinbase
  | extcodesize
  | extcodehash
  | gaslimit
  | gasprice
  | number
  | origin
  | prevrandao
  | returndatasize
  | selfbalance
  | timestamp
  | msize
  | sload
  | tload
  | mload
  | mstore
  | mstore8
  | mcopy
  | calldatacopy
  | codecopy
  | extcodecopy
  | returndatacopy
  | keccak256
  | sstore
  | tstore
  | log0
  | log1
  | log2
  | log3
  | log4
  | stop
  | «return»
  | revert
  | invalid
  | gas
  | call
  | callcode
  | delegatecall
  | staticcall
  | create
  | create2
  | selfdestruct
  | memoryguard
  | dataoffset
  | datasize
  deriving DecidableEq, BEq, Repr

def Opcode.ofName? : String → Option Opcode
  | "add" => some .add
  | "addmod" => some .addmod
  | "and" => some .and
  | "byte" => some .byte
  | "clz" => some .clz
  | "div" => some .div
  | "eq" => some .eq
  | "exp" => some .exp
  | "gt" => some .gt
  | "iszero" => some .iszero
  | "lt" => some .lt
  | "mod" => some .mod
  | "mul" => some .mul
  | "mulmod" => some .mulmod
  | "not" => some .not
  | "or" => some .or
  | "sar" => some .sar
  | "sdiv" => some .sdiv
  | "sgt" => some .sgt
  | "shl" => some .shl
  | "shr" => some .shr
  | "signextend" => some .signextend
  | "slt" => some .slt
  | "smod" => some .smod
  | "sub" => some .sub
  | "xor" => some .xor
  | "pop" => some .pop
  | "address" => some .address
  | "balance" => some .balance
  | "basefee" => some .basefee
  | "blobbasefee" => some .blobbasefee
  | "blobhash" => some .blobhash
  | "blockhash" => some .blockhash
  | "caller" => some .caller
  | "callvalue" => some .callvalue
  | "calldataload" => some .calldataload
  | "calldatasize" => some .calldatasize
  | "chainid" => some .chainid
  | "codesize" => some .codesize
  | "coinbase" => some .coinbase
  | "extcodesize" => some .extcodesize
  | "extcodehash" => some .extcodehash
  | "gaslimit" => some .gaslimit
  | "gasprice" => some .gasprice
  | "number" => some .number
  | "origin" => some .origin
  | "prevrandao" => some .prevrandao
  | "returndatasize" => some .returndatasize
  | "selfbalance" => some .selfbalance
  | "timestamp" => some .timestamp
  | "msize" => some .msize
  | "sload" => some .sload
  | "tload" => some .tload
  | "mload" => some .mload
  | "mstore" => some .mstore
  | "mstore8" => some .mstore8
  | "mcopy" => some .mcopy
  | "calldatacopy" => some .calldatacopy
  | "codecopy" => some .codecopy
  | "extcodecopy" => some .extcodecopy
  | "returndatacopy" => some .returndatacopy
  | "keccak256" => some .keccak256
  | "sstore" => some .sstore
  | "tstore" => some .tstore
  | "log0" => some .log0
  | "log1" => some .log1
  | "log2" => some .log2
  | "log3" => some .log3
  | "log4" => some .log4
  | "stop" => some .stop
  | "return" => some .«return»
  | "revert" => some .revert
  | "invalid" => some .invalid
  | "gas" => some .gas
  | "call" => some .call
  | "callcode" => some .callcode
  | "delegatecall" => some .delegatecall
  | "staticcall" => some .staticcall
  | "create" => some .create
  | "create2" => some .create2
  | "selfdestruct" => some .selfdestruct
  | "memoryguard" => some .memoryguard
  | "dataoffset" => some .dataoffset
  | "datasize" => some .datasize
  | _ => none

def Opcode.arity : Opcode → Nat
  | .address | .basefee | .blobbasefee | .caller | .callvalue | .calldatasize | .chainid
  | .codesize | .coinbase | .gaslimit | .gasprice | .number | .origin | .prevrandao
  | .returndatasize | .selfbalance | .timestamp | .msize | .stop | .invalid | .gas => 0
  | .clz | .iszero | .not | .pop | .balance | .blobhash | .blockhash | .calldataload
  | .extcodesize | .extcodehash | .sload | .tload | .mload | .selfdestruct | .memoryguard
  | .dataoffset | .datasize => 1
  | .add | .and | .byte | .div | .eq | .exp | .gt | .lt | .mod | .mul | .or | .sar | .sdiv
  | .sgt | .shl | .shr | .signextend | .slt | .smod | .sub | .xor | .mstore | .mstore8
  | .keccak256 | .sstore | .tstore | .log0 | .«return» | .revert => 2
  | .addmod | .mulmod | .mcopy | .calldatacopy | .codecopy | .returndatacopy | .log1
  | .create => 3
  | .extcodecopy | .log2 | .create2 => 4
  | .log3 => 5
  | .log4 | .delegatecall | .staticcall => 6
  | .call | .callcode => 7

/-- Yul result arity, including the signatures of operations refused in this frame model. -/
def Opcode.returnsWord : Opcode → Bool
  | .pop | .mstore | .mstore8 | .mcopy | .calldatacopy | .codecopy | .extcodecopy
  | .returndatacopy | .sstore | .tstore | .log0 | .log1 | .log2 | .log3 | .log4 | .stop
  | .«return» | .revert | .invalid | .selfdestruct => false
  | _ => true

inductive Refusal where
  | wrongArity (expected actual : Nat)
  | gasUnavailable
  | childCallUnavailable
  | creationUnavailable
  /-- The frame lacks transaction creation history and account finalization. -/
  | accountLifecycleUnavailable
  | objectLayoutUnavailable
  deriving DecidableEq, BEq, Repr

inductive Result where
  | next (value : Option Word) (state : State)
  | halt (reason : Halt) (state : State)
  | refused (opcode : Opcode) (reason : Refusal)
  deriving Repr

end Solcore.Evm
