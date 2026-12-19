pragma solcore;

import * from std;

// `memory<t>`, `DynArray<t>` and `Ptr<t>` hold a word, not a value of `t`, so a
// data type may name itself through them.
enum Rose {
    Rose(uint256, memory<DynArray<memory<Rose>>>)
}

enum Left {
    Nil,
    Left(memory<Right>)
}
enum Right {
    Right(memory<Left>)
}

enum Ptr<t> {
    Ptr(word)
}
enum Linked {
    End,
    Link(word, Ptr<Linked>)
}

enum Box<a> {
    Box(a)
}
enum Nest<a> {
    Done(a),
    More(memory<Nest<Box<a>>>)
}

// A field may name a type declared after it.
struct Forward {
    later: Later;
}
struct Later {
    value: word;
}

function size(x: Rose, y: Left, z: Linked, n: Nest<word>, f: Forward) returns (word) {
    return 0;
}
