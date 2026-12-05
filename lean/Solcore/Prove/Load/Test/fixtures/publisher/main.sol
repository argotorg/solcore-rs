pragma solcore;
import {same as l} from left;
import {same as r} from right;
function top(x: word) returns (word) { return r(l(x)); }
trait Size<t> { function size(x: t) returns (word); }
impl Size<word> { function size(x: word) returns (word) { return 1; } }
function literalArms(x: word) returns (word) {
    match (x) {
        case 0x0 { return 0x0b; }
        case 0x2 { return 0x11; }
        default { return 0x7; }
    }
}
