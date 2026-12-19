pragma solcore;

import * from std;
import * from std.dispatch;

trait Q<t> {}

enum Foo {
    Foo
}

impl Q<Foo> {}

enum Box<a> {
    Box(a)
}

// Takes precedence over std's `StorageSize` default wherever `a: Q` holds.
default impl<a> StorageSize<Box<a>> where a: Q {
    function size(x: Proxy<Box<a>>) returns (word) {
        return 2;
    }
}

trait B<t> where t: StorageSize {
    function fb(x: t) returns (word);
}

// The premise gives the superclass `Box<a>: StorageSize` by the default above,
// for every `a`.
impl<a> B<Box<a>> where a: Q {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

function sizeViaB<v>(x: v) returns (word) where v: B {
    let p: Proxy<v> = Proxy;
    return StorageSize.size(p);
}

// The dictionary of `Box<t>: B` built here could take its superclass from this
// function's own `Box<t>: StorageSize` or from the impl's premise `t: Q`. Both
// are the default above, which every use of the impl gets.
function besideGiven<t>(x: t) returns (word) where t: Q, Box<t>: StorageSize {
    return sizeViaB(Box.Box(x));
}

contract SuperclassOfImplBesideEnclosingGiven {
    // #[() -> 2]
    function throughGiven() public returns (uint256) {
        return uint256(besideGiven(Foo.Foo));
    }

    // #[() -> 2]
    function direct() public returns (uint256) {
        return uint256(sizeViaB(Box.Box(Foo.Foo)));
    }
}
