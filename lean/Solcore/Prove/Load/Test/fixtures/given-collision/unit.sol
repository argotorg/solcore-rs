pragma solcore;
// `fn() -> word` and `fn(()) -> word` are two types in solcore-rs and one in the reader.
trait Marker<t> { function mark(x:t) returns(word); }
impl Marker<function() returns (word)> { function mark(x:function() returns (word)) returns(word) { return 22; } }
impl Marker<function(()) returns (word)> { function mark(x:function(()) returns (word)) returns(word) { return 11; } }
function zero() returns(word) { return 0; }
function unitArg(u:()) returns(word) { return 0; }
function pick<a,b>(z:a, x:b) returns(word) where a:Marker, b:Marker { return Marker.mark(x); }
function direct1() returns(word) { return Marker.mark(unitArg); }
function direct2() returns(word) { return Marker.mark(zero); }
function selected() returns(word) { return pick(zero, unitArg); }
