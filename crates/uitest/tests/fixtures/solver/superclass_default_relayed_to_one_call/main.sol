pragma solcore;

import * from std;

trait Q<t> {}

enum Foo {
    Foo
}

impl Q<Foo> {}

enum Box<a> {
    Box(a)
}

default impl<a> StorageSize<Box<a>> where a: Q {
    function size(x: Proxy<Box<a>>) returns (word) {
        return 2;
    }
}

trait B<t> where t: StorageSize {
    function fb(x: t) returns (word);
}

// Without `a: Q`, `relayed` below would build `Box<Foo>: B` with std's
// `StorageSize` as its superclass, and `both` would get that and the default
// above for the one predicate `Box<Foo>: StorageSize`.
impl<a> B<Box<a>> {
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

function both<u, w>(x: u, y: w) returns (word) where u: StorageSize, w: StorageSize {
    let a: Proxy<u> = Proxy;
    let b: Proxy<w> = Proxy;
    return 10 * StorageSize.size(a) + StorageSize.size(b);
}

impl<v> Relay<Runner<v>, v> {
    function push(r0: Runner<v>, x: v) returns (word) where v: B {
        return both(x, Box.Box(Foo.Foo));
    }
}

function relayed<t, r>(x: t, r0: r) returns (word) where r: Relay<Box<t>> {
    return Relay.push(r0, Box.Box(x));
}

function main() returns (word) {
    return relayed(Foo.Foo, Runner.R(Box.Box(Foo.Foo)));
}
