pragma solcore;
pragma no-bounded-variable-condition;
pragma no-patterson-condition;
pragma no-coverage-condition;
trait P<a,b> {}
trait Q<a> {}
impl<a,b> P<a,b> {}
impl<a,b> Q<a> where a:P<b> {}
function need<a>(x:a) returns(a) where a:Q { return x; }
function entry(x:word) returns(word) { return need(x); }
