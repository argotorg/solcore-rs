pragma solcore;
import facade;
import {Proxy as Witness, mapping, storage as Store, memory as Mem,
        panic as fail, bshlWord as leftWord, bshrWord as rightWord} from std;

type Byte = facade.U.uint8;
type Wide = facade.S.uint256;
type Text = facade.S.string;
type Map = mapping(bool => word);
type Slot = Store<Wide>;
type Region = Mem<Text>;

function narrow(x: Byte) returns (Byte) { return x; }
function wide(w: word) returns (Wide) { return facade.S.uint256.uint256(w); }
function witness() returns (Witness<integer>) { return @integer; }
function table(w: word) returns (Map) { return .mapping(w); }
function slot(w: word) returns (Slot) { return .storage(w); }
function region(w: word) returns (Region) { return .memory(w); }
function text(x: Text) returns (Text) { return x; }
function failAt(code: word) returns (()) { return fail(code); }
function failure() returns (function(word) returns (())) { return fail; }
function shift(w: word) returns (word) { return leftWord(w, rightWord(w, w)); }
function number() returns (word) { return 7; }
function stagedNumber() returns (integer) { return 9; }
function tupled(x: (word, bool)) returns ((word, bool)) { return x; }
function choice(x: sum<word, bool>) returns (sum<word, bool>) { return x; }
