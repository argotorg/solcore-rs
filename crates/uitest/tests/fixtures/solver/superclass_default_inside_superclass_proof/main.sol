pragma solcore;

pragma no-patterson-condition;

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

trait Mid<t> {}

impl<a> Mid<Box<a>> where Box<a>: StorageSize {}

trait Top<t> where t: Mid {}

// The proof of the superclass `Box<a>: Mid` needs `Box<a>: StorageSize`, which
// depends on `a`. Nothing uses the impl.
impl<a> Top<Box<a>> {}
