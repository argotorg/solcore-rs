pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(t) }
    enum Chain { End, Next(Holder<Chain>) }
    function make(x: t) returns (Holder<word>) { return Holder.Hold(x); }
    function main() {}
}
function entry() returns (word) { return 1; }
