pragma solcore;
pragma no-patterson-condition;
trait Flag<a> { function flag(x:a) returns(bool); }
default impl<a> Flag<a> { function flag(x:a) returns(bool) { return false; } }
impl Flag<word> { function flag(x:word) returns(bool) { return true; } }
trait Probe<a> { function probe(x:a) returns(bool); }
impl<a> Probe<a> where a:Flag {
    function probe(x:a) returns(bool) { return Flag.flag(x); }
}
function entry(x:word) returns(bool) { return Probe.probe(x); }
