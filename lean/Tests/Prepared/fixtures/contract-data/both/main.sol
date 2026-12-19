pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(t) }
    enum Chain { End, Next(Holder<Chain>) }
    function make(x: t) returns (Holder<word>) { return Holder.Hold(x); }
    function twice(x: t) returns (Holder<word>) { return make(x); }
    function fromWord(x: word) { let value = make(x); }
    function isEnd(x: Chain) returns (word) {
        match (x) {
            case .End { return 1; }
            case .Next(tail) { return 0; }
        }
    }
    function main() {}
}
contract Both<t, u> {
    struct Holder<a> { first: t; second: u; value: a; }
    type Example(a) = Holder<a>;
    function first<a>(x: Example<a>) returns (t) { return x.first; }
    function main() {}
}
contract Plain {
    enum Holder<a> { Hold(a) }
    function make(x: word) returns (Holder<word>) { return Holder.Hold(x); }
    function main() {}
}
