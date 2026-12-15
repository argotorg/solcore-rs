pragma solcore;

// std.external: typed handles to other contracts and the external calls made
// through them. A handle is the address of a contract that claims to implement
// some interface; the phantom `tag` tells handles of different interfaces apart.
import * from std;
import { SigString, sigStr } from std.dispatch;
import { address as address_, extcodesize, revert_, shl, shr, mstore, sstore, sload } from std.opcodes;

export {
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

impl<tag> SigString<Handle<tag>> {
    function sigStr(x: Proxy<Handle<tag>>) returns (string) {
        return "address";
    }
}

impl<tag> ABIAttribs<Handle<tag>> {
    function headSize(ty: Proxy<Handle<tag>>) returns (word) {
        return 32;
    }

    function isStatic(ty: Proxy<Handle<tag>>) returns (bool) {
        return true;
    }
}

impl<tag> ABIEncode<Handle<tag>> {
    function encodeInto(x: Handle<tag>, basePtr: word, offset: word, tail: word) returns (word) {
        mstore(basePtr + offset, Typedef.rep(x));
        return tail;
    }
}

impl<tag, reader> ABIDecode<ABIDecoder<Handle<tag>, reader>, Handle<tag>> where reader: WordReader {
    function decode(ptr: ABIDecoder<Handle<tag>, reader>, currentHeadOffset: word) returns (Handle<tag>) {
        let raw = WordReader.read(WordReader.advance(ptr, currentHeadOffset));
        require(shr(160, raw) == 0, Error(0x7cc04fa7)); // DirtyHigherBitsForAddress()
        return Typedef.abs(raw);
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
    function store(l: storage<Handle<tag>>, r: Handle<tag>) returns (()) {
        StorageType.store(Typedef.rep(l), r);
    }

    function load(l: storage<Handle<tag>>) returns (Handle<tag>) {
        return StorageType.load(Typedef.rep(l));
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
// type, a tuple of them, or `()`; the selector is folded at compile time.
function selectorOf<args>(comptime name: string, prx: Proxy<args>) returns (word) where args: SigString {
    return shl(224, shr(224, keccakLit(name + "(" + sigStr(@args) + ")")));
}

// Calls `name(args)` on `target` with no value and all remaining gas, and
// decodes a result of type `ret`. A failed call reverts with the callee's
// revert data. A call to an address without code returns no data, so decoding
// it reverts with ABIInputTruncated().
function externalCall<args, ret>(target: address, comptime name: string, arguments: args, prx: Proxy<ret>) returns (ret)
where args: SigString, args: ABIAttribs, args: ABIEncode, ABIDecoder<ret, MemoryWordReader>: ABIDecode<ret> {
    let ret = callOrRevert(target, selectorOf(name, @args), arguments);
    return abi_decode(ret, prx, @MemoryWordReader);
}

// Calls `name(args)` on `target` for a function that returns nothing. As in
// Solidity, it first reverts with empty data if `target` has no code, since
// such a call would otherwise succeed.
function externalCallUnit<args>(target: address, comptime name: string, arguments: args) returns (())
where args: SigString, args: ABIAttribs, args: ABIEncode {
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
