pragma solcore;
pragma no-patterson-condition;
enum Pair { Pair(word, word) }
enum Box<a> { Wrap(a) }
trait Same<a> { function same(x:a, y:a) returns(bool); }
trait Order<a> where a:Same { function less(x:a, y:a) returns(bool); }
trait Shape<a> where a:Order {
    function wide(x:a) returns(bool);
    function even(x:a) returns(bool);
}
trait Mark<a> where a:Order { function marked(x:a) returns(bool); }
impl Same<Pair> { function same(x:Pair, y:Pair) returns(bool) { return true; } }
impl Order<Pair> { function less(x:Pair, y:Pair) returns(bool) { return false; } }
impl Shape<Pair> {
    function wide(x:Pair) returns(bool) { return Order.less(x, x); }
    function even(x:Pair) returns(bool) { return Same.same(x, x); }
}
impl<a> Same<Box<a>> where a:Same { function same(x:Box<a>, y:Box<a>) returns(bool) { return true; } }
impl<a> Order<Box<a>> where a:Order { function less(x:Box<a>, y:Box<a>) returns(bool) { return true; } }
impl<a> Shape<Box<a>> where a:Order {
    function wide(x:Box<a>) returns(bool) { return Order.less(x, x); }
    function even(x:Box<a>) returns(bool) { return Same.same(x, x); }
}
impl<a> Mark<a> where a:Order { function marked(x:a) returns(bool) { return Order.less(x, x); } }
function entry(x:word) returns(bool) { return Shape.wide(Pair.Pair(x, x)); }
