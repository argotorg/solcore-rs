pragma solcore;

enum uint256 { uint256(word) }
enum Proxy<t> { Proxy }
enum mapping<member, index> { mapping(word) }
enum storage<t> { storage(word) }
enum memory<t> { memory(word) }
enum calldata<t> { calldata(word) }
enum returndata<t> { returndata(word) }
enum memref<t> { memref(word) }
enum arraySlice<t> { arraySlice(word) }
enum array<t> { array(word) }
enum DynArray<t> {}
enum string {}

function panic(code: word) returns (()) { return (); }
function bshlWord(amount: word, value: word) returns (word) { return value; }
function bshrWord(amount: word, value: word) returns (word) { return value; }
function make256(w: word) returns (uint256) { return uint256(w); }

export {uint256(*), Proxy(*), mapping(*), storage(*), memory(*), calldata(*),
        returndata(*), memref(*), arraySlice(*), array(*), DynArray, string, panic, bshlWord, bshrWord};
