pragma solcore;
import facade;
enum uint8 { uint8(word) }
enum uint256 { uint256(word) }
enum Proxy<t> { NoWitness, Proxy }
enum mapping<a, b> { mapping(word) }
enum storage<t> { storage(word) }
enum memory<t> { memory(word) }
enum string { string(bool) }
function panic(x: bool) returns (bool) { return x; }
function bshlWord(a: bool, b: bool) returns (bool) { return a; }
function bshrWord(a: bool, b: bool) returns (bool) { return b; }

type Narrow = uint8;
type Wide = uint256;
type Witness(t) = Proxy<t>;
type Table = mapping(bool => word);
type Slot = storage<bool>;
type Region = memory<word>;
type Text = string;
function narrow(w: word) returns (Narrow) { return uint8(w); }
function wide(w: word) returns (Wide) { return uint256(w); }
function witness() returns (Witness<integer>) { return @integer; }
function inferred() returns (@word) { let p = @word; return p; }
function fromStd() returns (facade.S.Proxy<word>) { return @word; }
function table(w: word) returns (Table) { return mapping(w); }
function slot(w: word) returns (Slot) { return storage(w); }
function region(w: word) returns (Region) { return memory(w); }
function text(x: bool) returns (Text) { return string(x); }
function failAt(x: bool) returns (bool) { return panic(x); }
function shift(x: bool) returns (bool) { return bshlWord(x, bshrWord(x,x)); }
