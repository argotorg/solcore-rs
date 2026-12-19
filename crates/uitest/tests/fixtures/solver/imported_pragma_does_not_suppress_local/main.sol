pragma solcore;

import pragma_scope_lib;

enum List<a> {
    Nil,
    Cons(a)
}

trait C<a, b, c> {}

impl<a, b> C<List<b>, a, List<a>> {}
impl<x> C<x, word, word> where x: C<word, word> {}
