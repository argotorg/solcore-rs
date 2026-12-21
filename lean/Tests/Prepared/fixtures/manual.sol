pragma solcore;
import * from std.Generic;
pragma no-generic-instance-for E;
enum E { E(word) }
impl Generic<E, word> {
    function from(x:E) returns (word) { match (x) { case E(w) { return w; } } }
    function to(x:word) returns (E) { return E(x); }
}
