pragma solcore;

//~ layout: refused
enum Box<a> {
    Box(a)
}
enum Nest<a> {
    Nil,
    Cons(a, Nest<Box<a>>)
}
function main(x: Nest<word>) returns (word) {
    return 0;
}
