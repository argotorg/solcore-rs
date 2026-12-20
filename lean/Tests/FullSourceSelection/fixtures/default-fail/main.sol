pragma solcore;
pragma no-patterson-condition;
enum Box<a> { Wrap(a) }
trait Q<a> {}
trait T<a> { function f(x:a) returns(word); }
default impl<a> T<a> { function f(x:a) returns(word) { return 1; } }
impl<a> T<Box<a>> where a:Q { function f(x:Box<a>) returns(word) { return 2; } }
impl Q<word> {}
function wordBox(x:word) returns(word) { return T.f(Box.Wrap(x)); }
function plain(x:bool) returns(word) { return T.f(x); }
function bad(x:bool) returns(word) { return T.f(Box.Wrap(x)); }
