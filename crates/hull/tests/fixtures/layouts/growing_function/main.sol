pragma solcore;

//~ layout: refused
// A function type stores its parameters, so `A` holds an `A` with a growing
// argument.
enum A<u> {
    End,
    Next(function (A<(u, word)>) returns (word))
}

function main(x: A<word>) returns (word) {
    return 0;
}
