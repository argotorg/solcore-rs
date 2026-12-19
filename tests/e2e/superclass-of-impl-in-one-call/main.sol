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

// The premise gives the superclass `Box<a>: StorageSize` by the default above.
impl<a> B<Box<a>> where a: Q {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

trait Relay<r, v> {
    function push(r0: r, x: v) returns (word) where v: B;
}

enum Runner<v> {
    R(v)
}

enum Reversed<v> {
    R(v)
}

function both<u, w>(x: u, y: w) returns (word) where u: StorageSize, w: StorageSize {
    let a: Proxy<u> = Proxy;
    let b: Proxy<w> = Proxy;
    return 10 * StorageSize.size(a) + StorageSize.size(b);
}

function bothReversed<u, w>(x: u, y: w) returns (word) where w: StorageSize, u: StorageSize {
    let a: Proxy<u> = Proxy;
    let b: Proxy<w> = Proxy;
    return 10 * StorageSize.size(a) + StorageSize.size(b);
}

// At `v = Box<Foo>`, `both` gets `Box<Foo>: StorageSize` twice: as the
// superclass of `v: B`, which `relayed` built, and as solved here. Both are the
// default above, in either order of `both`'s constraints.
impl<v> Relay<Runner<v>, v> {
    function push(r0: Runner<v>, x: v) returns (word) where v: B {
        return both(x, Box.Box(Foo.Foo));
    }
}

impl<v> Relay<Reversed<v>, v> {
    function push(r0: Reversed<v>, x: v) returns (word) where v: B {
        return bothReversed(x, Box.Box(Foo.Foo));
    }
}

function relayed<t, r>(x: t, r0: r) returns (word) where t: Q, r: Relay<Box<t>> {
    return Relay.push(r0, Box.Box(x));
}

contract SuperclassOfImplInOneCall {
    // #[() -> 22]
    function inOrder() public returns (uint256) {
        return uint256(relayed(Foo.Foo, Runner.R(Box.Box(Foo.Foo))));
    }

    // #[() -> 22]
    function reversed() public returns (uint256) {
        return uint256(relayed(Foo.Foo, Reversed.R(Box.Box(Foo.Foo))));
    }
}
