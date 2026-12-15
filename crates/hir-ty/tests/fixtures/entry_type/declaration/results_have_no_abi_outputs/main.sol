pragma solcore;
pragma no-coverage-condition Deliver;

import * from std;
import * from std.dispatch;

enum Ctx {
    Ctx
}

impl<args> Deliver<Ctx, args> {
    function deliver(x: Ctx, a: args) returns (()) {
        return;
    }
}

contract Entry {
    function k() public returns (Ctx) {
        return Ctx.Ctx;
    }
}
