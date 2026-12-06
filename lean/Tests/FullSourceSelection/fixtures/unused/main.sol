pragma solcore;
pragma no-bounded-variable-condition Q;
trait Q<a> {}
impl<a,b> Q<a> {}
function entry(x:word) returns(word) { return x; }
