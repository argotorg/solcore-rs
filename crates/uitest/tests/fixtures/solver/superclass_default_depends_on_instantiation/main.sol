pragma solcore;

import * from std;

trait P<t> {}

trait Q<t> {}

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

// Which default gives the superclass `Box<a>: StorageSize` depends on `a`.
impl<a> B<Box<a>> {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

trait A<t> {
    function fa(x: t) returns (word);
}

enum Pair<a> {
    Pair(a, a)
}

default impl<a> A<Pair<a>> where a: P {
    function fa(x: Pair<a>) returns (word) {
        return 1;
    }
}

default impl<a> A<Pair<a>> where a: Q {
    function fa(x: Pair<a>) returns (word) {
        return 2;
    }
}

trait C<t> where t: A {
    function fc(x: t) returns (word);
}

// Wherever `a: Q` holds as well, both defaults give `Pair<a>: A`.
impl<a> C<Pair<a>> where a: P {
    function fc(x: Pair<a>) returns (word) {
        return 20;
    }
}
