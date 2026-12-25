pragma solcore;

// std.external: typed handles to other contracts and the external calls made
// through them. A handle is the address of a contract that claims to implement
// some interface; the phantom `tag` tells handles of different interfaces apart.
import * from std;
import { MethodFields, TupleValue as ExternalTuple } from std.dispatch;
import { address as address_, extcodesize, revert_, shl, shr, sstore, sload } from std.opcodes;

export {
    // The calls generated for an interface wrap tuple parameters in TupleValue.
    // Under this alias a module can import std.dispatch and std.external whole.
    ExternalTuple(*),
    Handle(*),
    ToAddress,
    externalCall,
    externalCallUnit,
    hasCode,
    selectorOf,
    thisAddress,
    toAddress
};

// --- Addresses ---

// The address that a value denotes: an address itself, or the target of a
// handle. It is the one way to get the address out of a handle.
trait ToAddress<t> {
    function toAddress(x: t) returns (address);
}

function toAddress<t>(x: t) returns (address) where t: ToAddress {
    return ToAddress.toAddress(x);
}

impl ToAddress<address> {
    function toAddress(x: address) returns (address) {
        return x;
    }
}

// The address of the executing contract.
function thisAddress() returns (address) {
    return address(address_());
}

// Whether `a` holds code. A call to an address without code succeeds with
// empty return data, so calls that expect no result check this first.
function hasCode(a: address) returns (bool) {
    return extcodesize(Typedef.rep(a)) != 0;
}

// --- Handles ---

// A handle is represented, stored and ABI-encoded exactly as an address.
struct Handle<tag> {
    target: address;
}

impl<tag> Typedef<Handle<tag>, word> {
    function abs(w: word) returns (Handle<tag>) {
        return Handle(address(w));
    }

    function rep(x: Handle<tag>) returns (word) {
        return Typedef.rep(x.target);
    }
}

impl<tag> ToAddress<Handle<tag>> {
    function toAddress(x: Handle<tag>) returns (address) {
        return x.target;
    }
}

impl<tag> Eq<Handle<tag>> {
    function eq(x: Handle<tag>, y: Handle<tag>) returns (bool) {
        return Eq.eq(x.target, y.target);
    }
}

// The external ABI sees a handle as its address: it is spelled `address`,
// and decoding rejects the dirty higher bits that `address` rejects.
impl<tag> ABIRepr<Handle<tag>, address> {
    function toABI(x: Handle<tag>) returns (address) {
        return x.target;
    }

    function fromABI(x: address) returns (Handle<tag>) {
        return Handle(x);
    }
}

// A handle is also `Typedef<word>`, whose single-word ABIAttribs fallback
// would compete with the one ABIRepr gives, so its layout is written out.
impl<tag> ABIAttribs<Handle<tag>> {
    function headSize(ty: Proxy<Handle<tag>>) returns (word) {
        return 32;
    }

    function isStatic(ty: Proxy<Handle<tag>>) returns (bool) {
        return true;
    }
}

impl<tag> StorageSize<Handle<tag>> {
    function size(x: Proxy<Handle<tag>>) returns (word) {
        return 1;
    }
}

impl<tag> StorageType<Handle<tag>> {
    function load(ptr: word) returns (Handle<tag>) {
        let a: address = StorageType.load(ptr);
        return Handle(a);
    }

    function store(ptr: word, value: Handle<tag>) returns (()) {
        StorageType.store(ptr, value.target);
    }
}

impl<tag> CanStore<storage<Handle<tag>>, Handle<tag>> {
    function store(l: storage<Handle<tag>>, r: Handle<tag>) returns (()) where storage<Handle<tag>>: CanWrite<Handle<tag>> {
        CanWrite.write(l, r);
    }
    function load(l: storage<Handle<tag>>) returns (Handle<tag>) {
        return StorageType.load(Typedef.rep(l));
    }
}

impl<tag> CanWrite<storage<Handle<tag>>, Handle<tag>> {
    function write(l: storage<Handle<tag>>, r: Handle<tag>) returns (()) {
        StorageType.store(Typedef.rep(l), r);
    }
}

impl<tag> StorageCopy<Handle<tag>> {
    function copySlot(dst: storage<Handle<tag>>, src: storage<Handle<tag>>) returns (()) {
        sstore(Typedef.rep(dst), sload(Typedef.rep(src)));
    }
}

// --- External calls ---

// The selector of the function `name` taking `args`, as a word with the four
// selector bytes in its most significant position. `args` is a parameter
// type, a tuple of them, or `()`; a parameter that is itself a tuple is a
// `TupleValue`, which keeps it apart from the list of parameters. The selector
// is folded at compile time.
function selectorOf<args>(comptime name: string, prx: Proxy<args>) returns (word) where args: MethodFields {
    return shl(224, shr(224, keccakLit(name + "(" + MethodFields.methodFields(@args) + ")")));
}

// Calls `name(args)` on `target` with no value and all remaining gas, and
// decodes a result of type `ret`. A failed call reverts with the callee's
// revert data. A call to an address without code returns no data, so decoding
// it reverts with ABIInputTruncated().
function externalCall<args, ret>(target: address, comptime name: string, arguments: args, prx: Proxy<ret>) returns (ret)
where args: MethodFields, args: ABIAttribs, args: ABIEncode, ABIDecoder<ret, MemoryWordReader>: ABIDecode<ret> {
    let ret = callOrRevert(target, selectorOf(name, @args), arguments);
    return abi_decode(ret, prx, @MemoryWordReader);
}

// Calls `name(args)` on `target` for a function that returns nothing. As in
// Solidity, it first reverts with empty data if `target` has no code, since
// such a call would otherwise succeed.
function externalCallUnit<args>(target: address, comptime name: string, arguments: args) returns (())
where args: MethodFields, args: ABIAttribs, args: ABIEncode {
    if (!hasCode(target)) {
        revert_(0, 0);
    }
    callOrRevert(target, selectorOf(name, @args), arguments);
}

function callOrRevert<args>(target: address, selector: word, arguments: args) returns (memory<bytes>)
where args: ABIAttribs, args: ABIEncode {
    let payload = concat(truncate(to_bytes(bytes32(selector)), 4), abi_encode(arguments));
    match (raw_call(target, uint256(0), payload)) {
        case (ok, ret) {
            if (!ok) {
                revert_(MemoryPointer.ptr(ret), MemorySize.len(ret));
            }
            return ret;
        }
    }
}
