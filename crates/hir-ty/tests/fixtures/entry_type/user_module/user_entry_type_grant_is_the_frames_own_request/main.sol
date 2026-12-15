pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;

enum Ctx {
    Ctx
}

impl EntryContext<Ctx> {
    function enter(p: Proxy<Ctx>) returns (Ctx) {
        return Ctx;
    }
}

// EntryContext supplies Ctx. Delivery checks VERIFY and reads the frame's scope.
impl GrantContext<Ctx> {}

contract C {
    function validate(c: Ctx) public returns (Grant) {
        return grantBoth();
    }
}
