pragma solcore;

import * from std;
import * from std.dispatch;

enum Ctx {
    Ctx
}

impl EntryContext<Ctx> {
    function enter(p: Proxy<Ctx>) returns (Ctx) {
        return Ctx;
    }
}

contract Entry {
    function h(x: word, c: Ctx) public returns (word) {
        return x;
    }
}
