pragma solcore;
trait Flag<a> { function flag(x:a) returns(bool); }
trait Tag<a> {}
trait Probe<a> { function probe<b>(x:a,y:b) returns(bool) where b:Tag, b:Flag; }
impl Flag<word> { function flag(x:word) returns(bool) { return true; } }
impl Tag<word> {}
impl Probe<bool> {
    function probe<c>(x:bool,y:c) returns(bool) where c:Flag { return Flag.flag(y); }
}
function entry(x:word) returns(bool) { return Probe.probe(true,x); }
