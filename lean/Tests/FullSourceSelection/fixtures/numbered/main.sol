pragma solcore;
import { T as A } from left;
import { T as B } from right;
trait Val<t> { function val(x: t) returns (word); }
impl Val<A> { function val(x: A) returns (word) { return 1; } }
impl Val<B> { function val(x: B) returns (word) { return 2; } }
function main() returns (word) { return Val.val(B.B()); }
