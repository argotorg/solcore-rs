pragma solcore;
export {Flag, Box(*)};
enum Box { Wrap(word) }
trait Flag<a> { function flag(x:a) returns(bool); }
impl Flag<Box> { function flag(x:Box) returns(bool) { return true; } }
