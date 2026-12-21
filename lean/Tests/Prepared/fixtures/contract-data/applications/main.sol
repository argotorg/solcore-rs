pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(t) }
    enum Chain { End, Next(Holder<Chain>) }
    function make(x: t) returns (Holder<word>) { return Holder.Hold(x); }
    function twice(x: t) returns (Holder<word>) { return make(x); }
    function fromWord(x: word) { let value = make(x); }
    function main() {}
}
