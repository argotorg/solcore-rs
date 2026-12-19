pragma solcore;
trait Generic<t, r> { function from(x: t) returns (r); function to(x: r) returns (t); }
enum E { E(word) }
impl Generic<E, word> {
    function from(x: E) returns (word) { return 1; }
    function to(x: word) returns (E) { return E(x); }
}
function entry() returns (word) { return 1; }
