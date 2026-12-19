pragma solcore;

contract C {
    x: word;
    x: word;
    x: bool;
    function main() {}
}
trait Repeated<T> {
    function f(x: T);
    function f(x: word);
}
trait P<T> {
    function use(x: T);
}
impl P<word> {
    function use(x: word) {}
    function use(x: word) {}
}
