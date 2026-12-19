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

// Outranks the default above at `Box<Foo>`.
impl StorageSize<Box<Foo>> {
    function size(x: Proxy<Box<Foo>>) returns (word) {
        return 7;
    }
}

trait B<t> where t: StorageSize {
    function fb(x: t) returns (word);
}

// An impl for one instance decides `Box<a>: StorageSize` at that instance, so
// neither the default nor the premise gives it for every `a`.
impl<a> B<Box<a>> where a: Q {
    function fb(x: Box<a>) returns (word) {
        return 10;
    }
}

// Generic code is refused alike.
function sizeOfBox<t>(x: t) returns (word) where t: Q {
    let p: Proxy<Box<t>> = Proxy;
    return StorageSize.size(p);
}
