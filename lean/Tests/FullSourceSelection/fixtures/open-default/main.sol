pragma solcore;
pragma no-patterson-condition;
enum Box<a> { Wrap(a) }
trait Q<a> {}
trait R<a> {}
trait T<a> { function f(x:a) returns(bool); }
impl<a> R<a> {}
impl Q<word> {}
default impl<a> T<a> where a:R { function f(x:a) returns(bool) { return false; } }
default impl<a> T<Box<a>> where a:Q { function f(x:Box<a>) returns(bool) { return true; } }
function generic<a>(x:Box<a>) returns(bool) { return T.f(x); }
function entry(x:bool) returns(bool) { return generic(Box.Wrap(x)); }
