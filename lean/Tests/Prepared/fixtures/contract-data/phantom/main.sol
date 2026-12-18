pragma solcore;
contract Box<t> {
    enum Opt<u> { None, Some(u) }
    function get(o: Opt<word>) returns (word) {
        match (o) { case .Some(x) { return x; } case .None { return 0; } }
    }
    function main() { let v = get(Opt.Some(7)); }
}
