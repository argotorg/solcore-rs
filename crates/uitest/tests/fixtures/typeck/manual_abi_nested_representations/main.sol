pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;
import * from x;

enum Box<a> {
    Box(a)
}
enum Wrap<a> {
    Wrap(Box<a>)
}

contract C {
    function inspect() public returns (Box<Wrap<X>>) {
        return Box.Box(Wrap.Wrap(Box.Box(X.X(1))));
    }
}
