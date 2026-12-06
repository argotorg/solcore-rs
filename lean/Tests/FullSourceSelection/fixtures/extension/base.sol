pragma solcore;
pragma no-patterson-condition;
export {Flag, Probe};
trait Flag<a> { function flag(x:a) returns(bool); }
default impl<a> Flag<a> { function flag(x:a) returns(bool) { return false; } }
trait Probe<a> where a:Flag { function probe(x:a) returns(bool); }
impl<a> Probe<a> where a:Flag {
    function probe(x:a) returns(bool) { return Flag.flag(x); }
}
