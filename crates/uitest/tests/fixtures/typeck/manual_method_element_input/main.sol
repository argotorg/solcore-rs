pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum Elem {
    Elem(uint256)
}
impl MethodElement<Elem> {
    function methodElement(p: Proxy<Elem>) returns (string) {
        return "custom";
    }
}
contract C {
    function f(x: calldata<array<Elem>>) public {}
}
