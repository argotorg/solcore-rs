pragma solcore; pragma no-bounded-variable-condition; pragma no-patterson-condition;
trait P<a,b> {} trait Q<a> {} impl<a,b> Q<a> where a:P<b> {}
function f<a>(x:a) returns(a) where a:Q {return x;}
function use<a>(x:a) returns(a) where a:P<word>, a:P<bool> {return f(x);}
