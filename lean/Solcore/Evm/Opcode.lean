import Solcore.Evm.Operations
import Solcore.Evm.OutsideLaws

/-! Dispatcher for already evaluated Yul operands in source argument order. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word)

def Opcode.run (op : Opcode) (args : List Word) (s : State) : Result :=
  match op, args with
  | .add, [a, b] => .next (some (Evm.add a b s)) s
  | .addmod, [a, b, c] => .next (some (Evm.addmod a b c s)) s
  | .and, [a, b] => .next (some (Evm.and a b s)) s
  | .byte, [a, b] => .next (some (Evm.byte a b s)) s
  | .clz, [a] => .next (some (Evm.clz a s)) s
  | .div, [a, b] => .next (some (Evm.div a b s)) s
  | .eq, [a, b] => .next (some (Evm.eq a b s)) s
  | .exp, [a, b] => .next (some (Evm.exp a b s)) s
  | .gt, [a, b] => .next (some (Evm.gt a b s)) s
  | .iszero, [a] => .next (some (Evm.iszero a s)) s
  | .lt, [a, b] => .next (some (Evm.lt a b s)) s
  | .mod, [a, b] => .next (some (Evm.mod a b s)) s
  | .mul, [a, b] => .next (some (Evm.mul a b s)) s
  | .mulmod, [a, b, c] => .next (some (Evm.mulmod a b c s)) s
  | .not, [a] => .next (some (Evm.not a s)) s
  | .or, [a, b] => .next (some (Evm.or a b s)) s
  | .sar, [a, b] => .next (some (Evm.sar a b s)) s
  | .sdiv, [a, b] => .next (some (Evm.sdiv a b s)) s
  | .sgt, [a, b] => .next (some (Evm.sgt a b s)) s
  | .shl, [a, b] => .next (some (Evm.shl a b s)) s
  | .shr, [a, b] => .next (some (Evm.shr a b s)) s
  | .signextend, [a, b] => .next (some (Evm.signextend a b s)) s
  | .slt, [a, b] => .next (some (Evm.slt a b s)) s
  | .smod, [a, b] => .next (some (Evm.smod a b s)) s
  | .sub, [a, b] => .next (some (Evm.sub a b s)) s
  | .xor, [a, b] => .next (some (Evm.xor a b s)) s
  | .pop, [a] => .next none (Evm.pop a s)
  | .address, [] => .next (some (Evm.address s)) s
  | .balance, [a] => .next (some (Evm.balance a s)) s
  | .basefee, [] => .next (some (Evm.basefee s)) s
  | .blobbasefee, [] => .next (some (Evm.blobbasefee s)) s
  | .blobhash, [a] => .next (some (Evm.blobhash a s)) s
  | .blockhash, [a] => .next (some (Evm.blockhash a s)) s
  | .caller, [] => .next (some (Evm.caller s)) s
  | .callvalue, [] => .next (some (Evm.callvalue s)) s
  | .calldataload, [a] => .next (some (Evm.calldataload a s)) s
  | .calldatasize, [] => .next (some (Evm.calldatasize s)) s
  | .chainid, [] => .next (some (Evm.chainid s)) s
  | .codesize, [] => .next (some (Evm.codesize s)) s
  | .coinbase, [] => .next (some (Evm.coinbase s)) s
  | .extcodesize, [a] => .next (some (Evm.extcodesize a s)) s
  | .extcodehash, [a] => .next (some (Evm.extcodehash a s)) s
  | .gaslimit, [] => .next (some (Evm.gaslimit s)) s
  | .gasprice, [] => .next (some (Evm.gasprice s)) s
  | .number, [] => .next (some (Evm.number s)) s
  | .origin, [] => .next (some (Evm.origin s)) s
  | .prevrandao, [] => .next (some (Evm.prevrandao s)) s
  | .returndatasize, [] => .next (some (Evm.returndatasize s)) s
  | .selfbalance, [] => .next (some (Evm.selfbalance s)) s
  | .timestamp, [] => .next (some (Evm.timestamp s)) s
  | .msize, [] => Evm.msize s
  | .sload, [a] => .next (some (Evm.sload a s)) s
  | .tload, [a] => .next (some (Evm.tload a s)) s
  | .mload, [a] => Evm.mload a s
  | .mstore, [a, b] => Evm.mstore a b s
  | .mstore8, [a, b] => Evm.mstore8 a b s
  | .mcopy, [a, b, c] => Evm.mcopy a b c s
  | .calldatacopy, [a, b, c] => Evm.calldatacopy a b c s
  | .codecopy, [a, b, c] => Evm.codecopy a b c s
  | .extcodecopy, [a, b, c, d] => Evm.extcodecopy a b c d s
  | .returndatacopy, [a, b, c] => Evm.returndatacopy a b c s
  | .keccak256, [a, b] => Evm.keccak256 a b s
  | .sstore, [a, b] => .next none (Evm.sstore a b s)
  | .tstore, [a, b] => .next none (Evm.tstore a b s)
  | .log0, [a, b] => Evm.log0 a b s
  | .log1, [a, b, c] => Evm.log1 a b c s
  | .log2, [a, b, c, d] => Evm.log2 a b c d s
  | .log3, [a, b, c, d, e] => Evm.log3 a b c d e s
  | .log4, [a, b, c, d, e, f] => Evm.log4 a b c d e f s
  | .stop, [] => Evm.stop s
  | .«return», [a, b] => Evm.«return» a b s
  | .revert, [a, b] => Evm.revert a b s
  | .invalid, [] => Evm.invalid s
  | .gas, [] => Evm.gas s
  | .call, [a, b, c, d, e, f, g] => Evm.call a b c d e f g s
  | .callcode, [a, b, c, d, e, f, g] => Evm.callcode a b c d e f g s
  | .delegatecall, [a, b, c, d, e, f] => Evm.delegatecall a b c d e f s
  | .staticcall, [a, b, c, d, e, f] => Evm.staticcall a b c d e f s
  | .create, [a, b, c] => Evm.create a b c s
  | .create2, [a, b, c, d] => Evm.create2 a b c d s
  | .selfdestruct, [a] => Evm.selfdestruct a s
  | .memoryguard, [a] => .next (some (Evm.memoryguard a s)) s
  | .dataoffset, [a] => Evm.dataoffset a s
  | .datasize, [a] => Evm.datasize a s
  | .datacopy, [a, b, c] => Evm.datacopy a b c s
  | .setimmutable, [_, _, _] => .refused .setimmutable .objectLayoutUnavailable
  | .loadimmutable, [_] => .refused .loadimmutable .objectLayoutUnavailable
  | .linkersymbol, [_] => .refused .linkersymbol .objectLayoutUnavailable
  | _, _ => .refused op (.wrongArity op.arity args.length)

@[simp] theorem Opcode.run_memoryguard (size : Word) (s : State) : Opcode.memoryguard.run [size] s =
    .next (some (Evm.memoryguard size s)) s := rfl

@[simp] theorem Opcode.run_msize (s : State) : Opcode.msize.run [] s =
    .next (some (s.outside.msizeAt s.outside.cursor)) { s with outside := s.outside.advance } := rfl

@[simp] theorem Opcode.run_gas (s : State) : Opcode.gas.run [] s =
    .next (some (s.outside.gasAt s.outside.cursor)) { s with outside := s.outside.advance } := rfl

@[simp] theorem Opcode.run_call (g a v i n o k : Word) (s : State) :
    Opcode.call.run [g,a,v,i,n,o,k] s = (CallArgs.mk .call g a v i n o k).run s := rfl

@[simp] theorem Opcode.run_callcode (g a v i n o k : Word) (s : State) :
    Opcode.callcode.run [g,a,v,i,n,o,k] s = (CallArgs.mk .callcode g a v i n o k).run s := rfl

@[simp] theorem Opcode.run_delegatecall (g a i n o k : Word) (s : State) :
    Opcode.delegatecall.run [g,a,i,n,o,k] s =
      (CallArgs.mk .delegatecall g a Word.zero i n o k).run s := rfl

@[simp] theorem Opcode.run_staticcall (g a i n o k : Word) (s : State) :
    Opcode.staticcall.run [g,a,i,n,o,k] s =
      (CallArgs.mk .staticcall g a Word.zero i n o k).run s := rfl

@[simp] theorem Opcode.run_create (v i n : Word) (s : State) :
    Opcode.create.run [v,i,n] s = (CreateArgs.mk v i n none).run s := rfl

@[simp] theorem Opcode.run_create2 (v i n salt : Word) (s : State) :
    Opcode.create2.run [v,i,n,salt] s = (CreateArgs.mk v i n (some salt)).run s := rfl

@[simp] theorem Opcode.run_selfdestruct (a : Word) (s : State) :
    Opcode.selfdestruct.run [a] s = Evm.selfdestruct a s := rfl

end Solcore.Evm
