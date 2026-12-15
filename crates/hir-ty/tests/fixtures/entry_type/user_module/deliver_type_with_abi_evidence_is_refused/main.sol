pragma solcore;
pragma no-coverage-condition Deliver;

import * from std;
import * from std.dispatch;
import { mstore } from std.opcodes;

enum Out {
    Out(word)
}

impl<args> Deliver<Out, args> {
    function deliver(x: Out, a: args) returns (()) {
        return;
    }
}

impl ABIAttribs<Out> {
    function headSize(ty: Proxy<Out>) returns (word) {
        return 32;
    }
    function isStatic(ty: Proxy<Out>) returns (bool) {
        return true;
    }
}

impl ABIEncode<Out> {
    function encodeInto(x: Out, basePtr: word, offset: word, tail: word) returns (word) {
        match (x) {
            case Out(w) {
                mstore(basePtr + offset, w);
            }
        }
        return tail;
    }
}

impl SigString<Out> {
    function sigStr(p: Proxy<Out>) returns (string) {
        return "uint256";
    }
}

contract C {
    function g() public returns (Out) {
        return Out(7);
    }
}
