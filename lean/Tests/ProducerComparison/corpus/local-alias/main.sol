pragma solcore;
contract C<t> {
    type Id(a) = a;
    type Own = t;
    function keep(x: Id<Own>) returns (t) { return x; }
    function main() {}
}
function entry() returns (word) { return 1; }
