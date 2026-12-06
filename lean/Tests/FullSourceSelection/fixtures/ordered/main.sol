pragma solcore;
pragma no-patterson-condition;
trait Root<a> { function flag(x:a) returns(bool); }
trait Leaf<a> where a:Root { function keep(x:a) returns(bool); }
trait Probe<a> where a:Root { function probe(x:a) returns(bool); }
impl Root<word> { function flag(x:word) returns(bool) { return true; } }
impl Leaf<word> { function keep(x:word) returns(bool) { return true; } }
impl<a> Probe<a> where a:Leaf {
    function probe(x:a) returns(bool) { return Leaf.keep(x); }
}
function need<a>(x:a) returns(bool) where a:Leaf { return Root.flag(x); }
function entry(x:word) returns(bool) { return Probe.probe(x); }
function projected(x:word) returns(bool) { return need(x); }
