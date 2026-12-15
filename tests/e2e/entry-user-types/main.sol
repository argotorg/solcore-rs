pragma solcore;
pragma no-coverage-condition Deliver;

import * from std;
import * from std.dispatch;
import { caller, stop } from std.opcodes;

// Dispatch supplies the caller without reading call data.
enum CallerCtx {
    CallerCtx(word)
}

impl EntryContext<CallerCtx> {
    function enter(p: Proxy<CallerCtx>) returns (CallerCtx) {
        return CallerCtx(caller());
    }
}

enum Outcome {
    Outcome(bool)
}

impl<args> Deliver<Outcome, args> {
    function deliver(x: Outcome, a: args) returns (()) {
        match (x) {
            case Outcome(b) {
                if (b) {
                    stop();
                }
            }
        }
        revertWithError(Error(0xdeadbeef));
    }
}

contract EntryUserTypes {
    // #[(5) -> 5]
    function echo(c: CallerCtx, x: uint256) public returns (uint256) {
        return x;
    }

    // #[(1) -> ()]
    // #[(2) -> revert(0xdeadbeef)]
    function isOne(x: uint256) public returns (Outcome) {
        return Outcome(x == uint256(1));
    }
}
