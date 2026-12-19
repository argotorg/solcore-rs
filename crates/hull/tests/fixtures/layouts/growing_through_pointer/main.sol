pragma solcore;

//~ layout: finite-nonempty
// The argument grows at each step, but behind `Ptr`, which does not store it.
enum Box<a> {
    Box(a)
}
enum Ptr<t> {
    Ptr(word)
}
enum Nest<a> {
    Nil,
    Cons(a, Ptr<Nest<Box<a>>>)
}

function head(value: Nest<word>) returns (word) {
    match (value) {
        case Nest.Nil {
            return 0;
        }
        case Nest.Cons(x, _) {
            return x;
        }
    }
}

function main(input: word) returns (word) {
    return head(Nest.Cons(input, Ptr(0)));
}
