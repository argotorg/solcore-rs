pragma solcore;
import * from std hiding { ABITuple, string };
import * from std.dispatch hiding {
    Contract, Fallback, Method, NonPayable, Payable, RunContract, SigString, TupleValue,
    fallback_default_implementation
};

enum word {}
enum string {}
enum ABITuple<t> {
    ABITuple(t)
}
enum TupleValue<t> {
    TupleValue(t)
}
enum NonPayable {}
enum Payable {}
enum Contract<a, b> {
    Contract(a, b)
}
enum Fallback<a, b, c, d> {
    Fallback(Proxy<a>, Proxy<b>, Proxy<c>, d)
}
enum Method<a, b, c, d, e> {
    Method(Proxy<a>, Proxy<b>, Proxy<c>, Proxy<d>, e)
}
trait RunContract<t> {
    function exec(v: t) returns (());
}
trait SigString<t> {
    function sigStr(p: Proxy<t>) returns (string);
}
function fallback_default_implementation() {}

contract C {
    constructor(x: (uint256, bool)) {}
    function f(x: (uint256, bool)) public payable {}
}
