pragma solcore;

import * from std;

trait Q<t> {}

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

// The premise decides the superclass `Box<a>: StorageSize`.
impl<a> B<Box<a>> where a: Q {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

function sizeViaB<v>(x: v) returns (word) where v: B {
    let p: Proxy<v> = Proxy;
    return StorageSize.size(p);
}

// `Box<t>: B` needs the impl's premise `t: Q`, which this function does not
// state.
function loose<t>(x: t) returns (word) {
    return sizeViaB(Box(x));
}
