pragma solcore;

function phantom<T>() {}
type PhantomAlias(T) = word;
enum Empty<T> {
    Only
}
struct Tag<T> {
    value: word;
}
trait Left<T> {
    function f(x: T);
}
trait Right<T> {
    function f(x: T);
}
impl Left<word> {
    function f(x: word) {}
}
impl Right<word> {
    function f(x: word) {}
}
contract A<T> {
    x: word;
    function g<T>(x: T) returns (T) {
        return x;
    }
    function main() {}
}
contract B {
    x: bool;
    function main() {}
}

trait InAlias<T> {}
impl<T> InAlias<PhantomAlias<T>> {}

pragma no-bounded-variable-condition Pick;
pragma no-patterson-condition Pick;
pragma no-coverage-condition Fix;
trait Fix<A, B> {}
impl Fix<word, bool> {}
trait Pick<A> {
    function pick(x: A) returns (word);
}
impl<A, B> Pick<A> where A: Fix<B> {
    function pick(x: A) returns (word) {
        return 7;
    }
}
function selected(w: word) returns (word) {
    return Pick.pick(w);
}
