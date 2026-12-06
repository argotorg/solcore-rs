pragma solcore;
pragma no-bounded-variable-condition Flag;
pragma no-patterson-condition;
trait P<a,b> {}
trait Flag<a> { function flag(x:a) returns(bool); }
trait Probe<a> where a:Flag { function probe(x:a) returns(bool); }
impl P<word,bool> {}
impl<a,b> Flag<a> where a:P<b> { function flag(x:a) returns(bool) { return true; } }
impl Probe<word> where word:Flag { function probe(x:word) returns(bool) { return Flag.flag(x); } }
function entry(x:word) returns(bool) { return Probe.probe(x); }
