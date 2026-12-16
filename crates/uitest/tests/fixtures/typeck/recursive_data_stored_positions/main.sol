pragma solcore;

// `Box` stores its parameter, so a value of `Box<t>` holds a `t`.
enum Box<a> {
    Box(a)
}

enum Boxed {
    Empty,
    Boxed(Box<Boxed>)
}

enum Paired {
    Empty,
    Paired((word, Paired))
}

enum Called {
    Called(function (Called) returns (word))
}

// The argument grows at each step, and `Nest` is stored in itself.
enum Nest<a> {
    Done(a),
    More(Nest<Box<a>>)
}
