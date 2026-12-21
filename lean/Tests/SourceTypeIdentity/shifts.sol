pragma solcore;
pragma no-coverage-condition Shl, Shr;
trait ShiftAmount<n> { function amount(x: n) returns (word); }
trait Shl<t, n> { function bshl(l: t, r: n) returns (t); }
trait Shr<t, n> { function bshr(l: t, r: n) returns (t); }
impl<n> Shl<word, n> where n: ShiftAmount {
    function bshl(l: word, r: n) returns (word) { return l; }
}
impl<n> Shr<word, n> where n: ShiftAmount {
    function bshr(l: word, r: n) returns (word) { return l; }
}
