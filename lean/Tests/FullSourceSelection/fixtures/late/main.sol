pragma solcore;
pragma no-coverage-condition P;
pragma no-patterson-condition;
pragma no-bounded-variable-condition Q;
trait P<a,b> {}
trait Fix<a,b> {}
trait Q<a> {}
impl<a,b> P<a,b> {}
impl Fix<word,bool> {}
impl<a,b> Q<a> where a:P<b>, a:Fix<b> {}
function need<a>(x:a) returns(a) where a:Q { return x; }
function entry(x:word) returns(word) { return need(x); }
