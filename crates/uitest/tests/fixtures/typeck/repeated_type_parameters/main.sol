pragma solcore;

function free<T, T>() {}
type Alias(T, T) = T;
struct S<T, T> {
    value: T;
}
enum E<T, T> {
    Some(T)
}
contract C<T, T> {
    function method<U, U>() {}
    function main() {}
}
trait Repeated<T, T> {}
trait P<T> {
    function method<U, U>(x: T);
}
impl<T, T> P<T> {
    function method<V, V>(x: T) {}
}
