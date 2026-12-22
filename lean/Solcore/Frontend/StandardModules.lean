/-!
# Standard modules

Generated from `std/` by `python3 -B scripts/standard-modules.py --write`.
Run `python3 -B scripts/standard-modules.py --check` to check the tables.
-/

set_option autoImplicit false

namespace Solcore.Frontend

/-- The namespace of a name that a standard module exports. Constructors are no import items:
they are reached through their type. -/
inductive StandardExportNamespace where
  | function
  | type
  | trait
  deriving Repr, BEq, DecidableEq

/-- The modules of `std`, by path components. -/
def standardModulePaths : List (List String) :=
  [["std"],
    ["std", "ABIGeneric"],
    ["std", "Generic"],
    ["std", "StorageGeneric"],
    ["std", "dispatch"],
    ["std", "eip712"],
    ["std", "eip7951"],
    ["std", "external"],
    ["std", "opcodes"],
    ["std", "signed"],
    ["std", "unchecked", "signed"],
    ["std", "unchecked", "unsigned"],
    ["std", "unsigned"]]

/-- The functions `std.opcodes` exports, in its order: the 26 pure word functions,
which are builtins (`WordOpcode`), and the others, which read or change memory, storage,
the environment or control flow, and which Lean refuses where they are used. -/
def standardOpcodeNames : List String :=
  ["stop", "add", "mul", "sub", "div", "sdiv", "mod", "smod", "addmod", "mulmod", "exp",
    "signextend", "lt", "gt", "slt", "sgt", "eq", "iszero", "and", "or", "xor", "not", "byte",
    "shl", "shr", "sar", "clz", "keccak256", "address", "balance", "origin", "caller", "callvalue",
    "calldataload", "calldatasize", "calldatacopy", "codesize", "codecopy", "gasprice",
    "extcodesize", "extcodecopy", "returndatasize", "returndatacopy", "extcodehash", "blockhash",
    "coinbase", "timestamp", "number", "prevrandao", "gaslimit", "chainid", "selfbalance",
    "basefee", "blobhash", "blobbasefee", "pop", "mload", "mstore", "mstore8", "sload", "sstore",
    "msize", "gas", "tload", "tstore", "mcopy", "log0", "log1", "log2", "log3", "log4", "create",
    "call", "callcode", "return_", "delegatecall", "create2", "staticcall", "revert_", "invalid",
    "selfdestruct"]

/-- Each module of `std` other than `std.opcodes`, by path components, with the names
it exports and their namespaces, in its export order. A re-export is the module's own export. -/
def standardModuleExports :
    List (List String × List (String × StandardExportNamespace)) := [
  (["std"], [
      ("ABIAttribs", .trait), ("ABIDecode", .trait), ("ABIDecoder", .type), ("ABIElement", .type),
      ("ABIElementAttribs", .trait), ("ABIElementEncode", .trait), ("ABIEncode", .trait),
      ("ABIRepr", .trait), ("ABITuple", .type), ("Add", .trait), ("Array", .trait),
      ("ArrayPush", .trait), ("Assign", .trait), ("BitAnd", .trait), ("BitNot", .trait),
      ("BitOr", .trait), ("BitXor", .trait), ("Bounded", .trait), ("CalldataWordReader", .type),
      ("CanStore", .trait), ("CanWrite", .trait), ("ContractStorage", .type), ("Div", .trait),
      ("DynArray", .type), ("Error", .type), ("Eq", .trait), ("HasWordReader", .trait),
      ("IndexAccess", .trait), ("LVA", .trait), ("LValueIdxAccess", .trait), ("Length", .trait),
      ("MemberAccessProxy", .type), ("MemoryEncode", .trait), ("MemoryPointer", .trait),
      ("MemorySize", .trait), ("MemoryType", .trait), ("MemoryWordReader", .type), ("Mod", .trait),
      ("Mul", .trait), ("Num", .trait), ("Ord", .trait), ("Proxy", .type), ("RVA", .trait),
      ("RValueIdxAccess", .trait), ("ShiftAmount", .trait), ("Shl", .trait), ("Shr", .trait),
      ("StorageCopy", .trait), ("StorageSize", .trait), ("StorageType", .trait),
      ("StructField", .type), ("Sub", .trait), ("Typedef", .trait), ("WordReader", .trait),
      ("abi_decode", .function), ("abi_encode", .function), ("absurd", .function),
      ("addWord", .function), ("addmod", .function), ("allocateDynamicArray", .function),
      ("assignRef", .function), ("address", .type), ("address", .function),
      ("allocate_memory", .function), ("allocate_zeroed_memory", .function), ("and", .function),
      ("array", .type), ("arrayLitInit", .function), ("arrayLitNew", .function),
      ("assert", .function), ("byte", .type), ("bytes", .type), ("bytes4", .type),
      ("bytes4", .function), ("bytes32", .type), ("bandWord", .function), ("borWord", .function),
      ("bxorWord", .function), ("bnotWord", .function), ("bshlWord", .function),
      ("bshrWord", .function), ("calldata", .type), ("checkedIntegerWord", .function),
      ("concat", .function), ("concatLit", .function), ("ecrecover", .function), ("empty", .type),
      ("eqWord", .function), ("erc7201", .function), ("firstBytes4", .function),
      ("frombool", .function), ("ge", .function), ("getReader", .function),
      ("get_free_memory", .function), ("gt", .function), ("gtWord", .function),
      ("hash1", .function), ("hash2", .function), ("keccak256_", .function),
      ("keccakLit", .function), ("keccakWordLit", .function), ("le", .function),
      ("lidx", .function), ("loadBytesFromStorage", .function), ("log1", .function),
      ("lt", .function), ("mapping", .type), ("maxVal", .function), ("maxWord", .function),
      ("memberAccessBase", .function), ("memory", .type), ("memory_ref", .type), ("memref", .type),
      ("minWord", .function), ("msgSender", .function), ("msgValue", .function),
      ("mulmod", .function), ("ne", .function), ("not", .function), ("or", .function),
      ("newArray", .function), ("newArrayP", .function), ("newNestedArray", .function),
      ("out_of_bounds", .function), ("panic", .function), ("arraySlice", .type),
      ("sliceAll", .function), ("sliceFrom", .function), ("sliceRange", .function),
      ("sliceTo", .function), ("toArray", .function), ("uAddChecked", .function),
      ("uSubChecked", .function), ("uMulChecked", .function), ("uDivChecked", .function),
      ("uModChecked", .function), ("sAddChecked", .function), ("sSubChecked", .function),
      ("sMulChecked", .function), ("sDivChecked", .function), ("sModChecked", .function),
      ("raw_call", .function), ("readStorage", .function), ("returndata", .type),
      ("revertLit", .function), ("revertEmpty", .function), ("revertWithError", .function),
      ("require", .function), ("ridx", .function), ("ripemd160", .function),
      ("round_up_to_mul_of_32", .function), ("rval", .function), ("set_free_memory", .function),
      ("sha256", .function), ("slice", .type), ("slice_", .function), ("storage", .type),
      ("storeArrayLit", .function), ("storeBytesFromMemory", .function), ("string", .type),
      ("strlen", .function), ("strlenLit", .function), ("subWord", .function),
      ("truncate", .function), ("toWord", .function), ("to_bytes", .function),
      ("tobool", .function), ("uint256", .type), ("unimplemented", .function),
      ("zeroize_memory", .function)]),
  (["std", "ABIGeneric"], [
      ("ABIDeriving", .trait), ("encode", .function), ("decode", .function),
      ("encodeVariant", .function), ("abiSumReader", .function)]),
  (["std", "Generic"], [
      ("Generic", .trait)]),
  (["std", "StorageGeneric"], [
      ("StorageDeriving", .trait), ("loadGeneric", .function), ("storeGeneric", .function)]),
  (["std", "dispatch"], [
      ("ABIString", .trait), ("ABITypeString", .trait), ("Contract", .type), ("ExecMethod", .trait),
      ("Fallback", .type), ("Method", .type), ("MethodLevelCallvalueCheck", .trait),
      ("MethodFields", .trait), ("MethodElement", .trait), ("NonPayable", .type),
      ("Payable", .type), ("RunContract", .trait), ("RunDispatch", .trait), ("Selector", .trait),
      ("SigString", .trait), ("TupleValue", .type), ("do_exec", .function),
      ("fallback_default_implementation", .function), ("selector_matches", .function),
      ("sigStr", .function)]),
  (["std", "eip712"], [
      ("eip712Digest", .function), ("eip712DomainSeparator", .function)]),
  (["std", "eip7951"], [
      ("p256verify", .function)]),
  (["std", "external"], [
      ("ExternalTuple", .type), ("Handle", .type), ("ToAddress", .trait),
      ("externalCall", .function), ("externalCallUnit", .function), ("hasCode", .function),
      ("selectorOf", .function), ("thisAddress", .function), ("toAddress", .function)]),
  (["std", "signed"], [
      ("int8", .type), ("int8", .function), ("int16", .type), ("int16", .function),
      ("int32", .type), ("int32", .function), ("int64", .type), ("int64", .function),
      ("int128", .type), ("int128", .function), ("int256", .type), ("int256", .function)]),
  (["std", "unchecked", "signed"], [
      ("UncheckedAdd", .trait), ("UncheckedSub", .trait), ("UncheckedMul", .trait),
      ("UncheckedDiv", .trait), ("UncheckedMod", .trait)]),
  (["std", "unchecked", "unsigned"], [
      ("UncheckedAdd", .trait), ("UncheckedSub", .trait), ("UncheckedMul", .trait),
      ("UncheckedDiv", .trait), ("UncheckedMod", .trait), ("nonZeroDivisor", .function)]),
  (["std", "unsigned"], [
      ("uint8", .type), ("uint8", .function), ("uint16", .type), ("uint16", .function),
      ("uint32", .type), ("uint32", .function), ("uint64", .type), ("uint64", .function),
      ("uint128", .type), ("uint128", .function)])]

/-- Each std module's exports that another std module declares, by path components: the name,
that module and the item's name there. Any other export is the module's own declaration of the
name. The Rust compiler's `SC0111` compares exports by these origins. -/
def standardExportOrigins :
    List (List String × List (String × List String × String)) := [
  (["std", "external"], [
      ("ExternalTuple", ["std", "dispatch"], "TupleValue")]),
  (["std", "unchecked", "signed"], [
      ("UncheckedAdd", ["std", "unchecked", "unsigned"], "UncheckedAdd"),
      ("UncheckedSub", ["std", "unchecked", "unsigned"], "UncheckedSub"),
      ("UncheckedMul", ["std", "unchecked", "unsigned"], "UncheckedMul"),
      ("UncheckedDiv", ["std", "unchecked", "unsigned"], "UncheckedDiv"),
      ("UncheckedMod", ["std", "unchecked", "unsigned"], "UncheckedMod")])]

/-- Each std module's exported types that show constructors, with the constructors they show: a
type exported as `T(*)` shows all of its own. Any other exported type shows none, as an opaque
type does. -/
def standardExportConstructorsByModule :
    List (List String × List (String × List String)) := [
  (["std"], [
      ("ABIDecoder", ["ABIDecoder"]), ("ABITuple", ["ABITuple"]),
      ("CalldataWordReader", ["CalldataWordReader"]), ("ContractStorage", ["ContractStorage"]),
      ("Error", ["Error", "Empty", "Msg"]), ("MemberAccessProxy", ["MemberAccessProxy"]),
      ("MemoryWordReader", ["MemoryWordReader"]), ("Proxy", ["Proxy"]),
      ("StructField", ["StructField"]), ("array", ["array"]), ("byte", ["byte"]),
      ("bytes32", ["bytes32"]), ("calldata", ["calldata"]), ("empty", ["empty"]),
      ("mapping", ["mapping"]), ("memory", ["memory"]), ("arraySlice", ["arraySlice"]),
      ("returndata", ["returndata"]), ("slice", ["slice"]), ("storage", ["storage"]),
      ("uint256", ["uint256"])]),
  (["std", "dispatch"], [
      ("Contract", ["Contract"]), ("Fallback", ["Fallback"]), ("Method", ["Method"]),
      ("TupleValue", ["TupleValue"])]),
  (["std", "external"], [
      ("ExternalTuple", ["TupleValue"]), ("Handle", ["Handle"])])]

/-- Each std module's exported traits that it declares with methods, with the methods' names in
its order. An import that shows such a trait, by its name, by a wildcard or under a module
qualifier, shows its methods. The Rust compiler reads `e.m(args)` as a call of the unique
trait method `m` visible to the module, including std's methods. -/
def standardTraitMethodsByModule :
    List (List String × List (String × List String)) := [
  (["std"], [
      ("Typedef", ["abs", "rep"]), ("Eq", ["eq"]), ("Ord", ["gt"]), ("Add", ["add"]),
      ("Sub", ["sub"]), ("Mul", ["mul"]), ("Div", ["div"]), ("Mod", ["mod"]), ("BitAnd", ["band"]),
      ("BitOr", ["bor"]), ("BitXor", ["bxor"]), ("BitNot", ["bnot"]), ("ShiftAmount", ["amount"]),
      ("Shl", ["bshl"]), ("Shr", ["bshr"]), ("Bounded", ["minVal", "maxVal"]),
      ("Num", ["maxVal", "toWord", "fromWord", "fromInteger", "add", "sub", "gt"]),
      ("IndexAccess", ["get", "set"]), ("WordReader", ["read", "advance", "copyToMem"]),
      ("HasWordReader", ["getWordReader"]), ("MemoryType", ["loadFromMemory"]),
      ("ABIRepr", ["toABI", "fromABI"]), ("ABIAttribs", ["headSize", "isStatic"]),
      ("ABIEncode", ["encodeInto"]), ("ABIDecode", ["decode"]), ("ABIElementAttribs", ["headSize"]),
      ("ABIElementEncode", ["encodeElement"]), ("StorageSize", ["size"]),
      ("StorageType", ["load", "store"]), ("StorageCopy", ["copySlot"]), ("Length", ["length"]),
      ("Array", ["setLength", "pop"]), ("ArrayPush", ["push"]), ("LVA", ["acc"]), ("RVA", ["acc"]),
      ("Assign", ["assign"]), ("CanWrite", ["write"]), ("CanStore", ["store", "load"]),
      ("RValueIdxAccess", ["lookup"]), ("LValueIdxAccess", ["lookup"]), ("MemorySize", ["len"]),
      ("MemoryPointer", ["ptr"]), ("MemoryEncode", ["encodeInto"])]),
  (["std", "Generic"], [
      ("Generic", ["from", "to"])]),
  (["std", "dispatch"], [
      ("ABIString", ["append"]), ("SigString", ["sigStr"]), ("ABITypeString", ["typeStr"]),
      ("MethodFields", ["methodFields"]), ("MethodElement", ["methodElement"]),
      ("Selector", ["compute"]), ("ExecMethod", ["exec"]), ("RunDispatch", ["go"]),
      ("MethodLevelCallvalueCheck", ["checkCallvalue"]), ("RunContract", ["exec"])]),
  (["std", "external"], [
      ("ToAddress", ["toAddress"])]),
  (["std", "unchecked", "unsigned"], [
      ("UncheckedAdd", ["add"]), ("UncheckedSub", ["sub"]), ("UncheckedMul", ["mul"]),
      ("UncheckedDiv", ["div"]), ("UncheckedMod", ["mod"])])]

end Solcore.Frontend
