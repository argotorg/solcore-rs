pragma solcore;

// A trait of the program's own named Generic is an ordinary trait. The compiler
// derives representations only for std's Generic, so this call has no instance.
trait Generic<a, rep> {
    function from(x: a) returns (rep);
    function to(x: rep) returns (a);
}

enum Pair {
    Pair(word, word)
}

function convert(x: Pair) returns (pair<word, word>) {
    return Generic.from(x);
}
