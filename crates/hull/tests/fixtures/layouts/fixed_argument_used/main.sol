pragma solcore;

//~ layout: refused
enum Box<a> {
    Box(a)
}
enum Ignore<a> {
    Ignore
}
enum Grow<a> {
    Stop,
    Next(Grow<Box<a>>)
}
enum Root {
    Root(Box<Grow<word>>)
}
function main(x: Root) returns (word) {
    return 0;
}
