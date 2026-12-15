pragma solcore;

import * from std;
import * from std.Generic;

enum Ctx {
    Ctx(word)
}

impl Generic<Ctx, word> {
    function from(x: Ctx) returns (word) {
        match (x) {
            case Ctx(w) {
                return w;
            }
        }
    }

    function to(x: word) returns (Ctx) {
        return Ctx(x);
    }
}

impl EntryContext<Ctx> {
    function enter(p: Proxy<Ctx>) returns (Ctx) {
        return Ctx(0);
    }
}
