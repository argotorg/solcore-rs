pragma solcore;

trait Plain<T> {}
impl<A, B> Plain<A> {}

pragma no-bounded-variable-condition Relaxed;
trait Relaxed<T> {
    function go(x: T);
}
impl<A, B> Relaxed<A> {
    function go(x: A) {
        let methodOnly: B;
    }
}
