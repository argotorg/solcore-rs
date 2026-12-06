pragma solcore;
pragma no-bounded-variable-condition Q;
pragma no-patterson-condition;
trait P<a,b> { function read(x:a) returns(b); }
trait Flag<b> { function value(x:b) returns(bool); }
impl Flag<bool> { function value(x:bool) returns(bool) { return x; } }
trait Q<a> { function chosen(x:a) returns(bool); }
impl P<word,bool> { function read(x:word) returns(bool) { return true; } }
impl<a,b> Q<a> where a:P<b>, b:Flag {
    function chosen(x:a) returns(bool) { let y:b = P.read(x); return Flag.value(y); }
}
function entry(x:word) returns(bool) { return Q.chosen(x); }
