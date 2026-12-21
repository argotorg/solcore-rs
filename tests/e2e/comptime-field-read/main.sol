pragma solcore;

import * from std;
import * from std.dispatch;

struct P {
    x: word;
    y: word;
}
struct Q {
    inner: P;
    z: word;
}
struct G<a> {
    val: a;
}
enum Box<a> {
    Box(a)
}
type StaticG = comptime<G<word>>;
type GW = G<word>;

function takeStatic(comptime s: word) returns (word) {
    return s;
}
function staticParam(comptime p: P) returns (word) {
    return primAddWord(p.x, takeStatic(p.y));
}
function staticPattern(comptime b: Box<P>) returns (word) {
    match (b) {
        case (Box(p)) {
            return takeStatic(p.y);
        }
    }
}
function staticResult() returns (comptime<word>) {
    let p: comptime<P> = P(4, 5);
    return p.y;
}
function staticNested(comptime q: Q) returns (comptime<word>) {
    return q.inner.y;
}
function makeP() returns (comptime<P>) {
    return P(14, 15);
}

contract ComptimeFieldRead {
    // A field of a staged struct value is staged.
    // #[(5) -> 1]
    function letField(input: uint256) public returns (uint256) {
        let p: comptime<P> = P(1, 2);
        return uint256(p.x);
    }

    // #[(5) -> 2]
    function letFieldToStatic(input: uint256) public returns (uint256) {
        let p: comptime<P> = P(1, 2);
        return uint256(takeStatic(p.y));
    }

    // #[(5) -> 2]
    function nestedField(input: uint256) public returns (uint256) {
        let q: comptime<Q> = Q(P(1, 2), 3);
        return uint256(takeStatic(q.inner.y));
    }

    // #[(5) -> 6]
    function fieldWithRuntime(input: uint256) public returns (uint256) {
        let p: comptime<P> = P(1, 2);
        return uint256(primAddWord(p.x, Typedef.rep(input)));
    }

    // #[(5) -> 7]
    function paramField(input: uint256) public returns (uint256) {
        return uint256(staticParam(P(3, 4)));
    }

    // #[(5) -> 9]
    function patternField(input: uint256) public returns (uint256) {
        return uint256(staticPattern(Box(P(8, 9))));
    }

    // #[(5) -> 5]
    function resultField(input: uint256) public returns (uint256) {
        let r: comptime<word> = staticResult();
        return uint256(takeStatic(r));
    }

    // #[(5) -> 6]
    function nestedParam(input: uint256) public returns (uint256) {
        return uint256(staticNested(Q(P(5, 6), 7)));
    }

    // #[(5) -> 11]
    function genericField(input: uint256) public returns (uint256) {
        let g: comptime<G<word>> = G(11);
        return uint256(takeStatic(g.val));
    }

    // A generic struct through an alias of the staged type.
    // #[(5) -> 12]
    function aliasField(input: uint256) public returns (uint256) {
        let g: StaticG = G(12);
        return uint256(takeStatic(g.val));
    }

    // A generic struct through an alias inside `comptime<...>`.
    // #[(5) -> 13]
    function innerAliasField(input: uint256) public returns (uint256) {
        let g: comptime<GW> = G(13);
        return uint256(takeStatic(g.val));
    }

    // A field of a call's staged result.
    // #[(5) -> 15]
    function callResultField(input: uint256) public returns (uint256) {
        return uint256(takeStatic(makeP().y));
    }

    // A staged field as a staged condition.
    // #[(5) -> 10]
    function fieldCondition(input: uint256) public returns (uint256) {
        let p: comptime<P> = P(1, 2);
        let c: comptime<bool> = p.x == 1;
        if (c) {
            return uint256(10);
        }
        return uint256(20);
    }

    // A staged struct held in a staged let, then its field.
    // #[(5) -> 4]
    function copiedField(input: uint256) public returns (uint256) {
        let p: comptime<P> = P(3, 4);
        let q: comptime<P> = p;
        return uint256(takeStatic(q.y));
    }
}
