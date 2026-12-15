pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;
import { ICounter } from counter;

// `h.f(args)` on an interface handle means `I.f(h, args)`, where `I` is the
// interface whose handle `h` is. Two interfaces here declare `credit`, with
// different result types, so picking the wrong one does not type check.
interface IBank {
    function credit(amount: uint256) returns (uint256);
}

interface IPoints {
    function credit(amount: uint256) returns (bool);
}

function bank() returns (IBank) {
    return IBank(thisAddress());
}

// The contract calls itself through handles to its own address, so the
// interfaces' functions all reach `InterfaceMethods`.
contract InterfaceMethods implements ICounter, IBank {
    saved: ICounter;

    function add(x: uint256, y: uint256) public returns (uint256) {
        return x + y;
    }

    function credit(amount: uint256) public returns (uint256) {
        return amount + 1;
    }

    // #[(2, 3) -> 5]
    function viaParam(x: uint256, y: uint256) public returns (uint256) {
        return addWith(ICounter(thisAddress()), x, y);
    }

    function addWith(h: ICounter, x: uint256, y: uint256) public returns (uint256) {
        return h.add(x, y);
    }

    // #[(4, 6) -> 10]
    function viaLocal(x: uint256, y: uint256) public returns (uint256) {
        let h = ICounter(thisAddress());
        return h.add(x, y);
    }

    // #[(7, 8) -> 15]
    function viaField(x: uint256, y: uint256) public returns (uint256) {
        saved = ICounter(thisAddress());
        return saved.add(x, y);
    }

    // #[(9) -> 10]
    function viaCall(amount: uint256) public returns (uint256) {
        return bank().credit(amount);
    }

    // Both interfaces declare `credit`; each handle calls its own.
    // #[(20) -> 21]
    function sharedName(amount: uint256) public returns (uint256) {
        return bank().credit(amount);
    }

    function pointsCredit(points: IPoints, amount: uint256) public returns (bool) {
        return points.credit(amount);
    }

    // The method form and the qualified form are the same call.
    // #[(5, 5) -> true]
    function sameAsQualified(x: uint256, y: uint256) public returns (bool) {
        let h = ICounter(thisAddress());
        return h.add(x, y) == ICounter.add(h, x, y);
    }
}
