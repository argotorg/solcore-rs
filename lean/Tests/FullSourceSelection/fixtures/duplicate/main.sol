pragma solcore;
trait Tag<a> { function tag(x:a) returns(bool); }
default impl<a> Tag<a> { function tag(x:a) returns(bool) { return false; } }
impl Tag<word> { function tag(x:word) returns(bool) { return true; } }
function via<a>(x:a) returns(bool) where a:Tag, a:Tag { return Tag.tag(x); }
function entry(x:word) returns(bool) { return via(x); }
