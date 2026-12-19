pragma solcore;

// A field whose declared type is `comptime<T>` at its top, also through an
// alias, is refused at its declaration (SC0258): a value is known while
// compiling as a whole, and every field of a `comptime<S>` value is already
// comptime. `comptime<T>` inside a type argument is not a field's stage.
import * from std;

type Static = comptime<word>;

struct S {
    a: comptime<word>;
    b: word;
    c: Static;
}

enum E {
    One(comptime<word>),
    Two(word, comptime<(word, word)>)
}

enum Nest<a> {
    Leaf(a)
}

// Accepted: `comptime` inside a type argument.
enum Holder<a> {
    Next(Nest<comptime<a>>)
}

struct Plain {
    x: word;
    y: word;
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}

// Accepted: a field of a `comptime` value is comptime.
function fieldOfStaticValue() returns (word) {
    let p: comptime<Plain> = Plain(1, 2);
    return takeStatic(p.x);
}
