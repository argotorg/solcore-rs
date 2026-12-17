pragma solcore;

import * from std;

export { Q, Box(*), B, sizeViaB, boxed };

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

// With `a: Q`, the default above gives the superclass `Box<a>: StorageSize`
// for every `a`, so every use of this impl sizes a `Box` as 2.
impl<a> B<Box<a>> where a: Q {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

function sizeViaB<v>(x: v) returns (word) where v: B {
    let p: Proxy<v> = Proxy;
    return StorageSize.size(p);
}

// This module has no impl of `Q`. The caller's `t: Q` is the premise of
// `Box<t>: B`, which carries the impl's superclass.
function boxed<t>(x: t) returns (word) where t: Q {
    return sizeViaB(Box(x));
}
