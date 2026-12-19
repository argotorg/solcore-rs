pragma solcore;
pragma no-bounded-variable-condition P;
pragma no-patterson-condition;
trait P<a,b> {}
trait Q<a> {}
impl P<word,bool> {}
impl<a,b> Q<a> where a:P<b> {}
function f<a>(x:a) returns (a) where a:Q { return x; }
function w() returns (word) { return f(1); }
