pragma solcore;
type Static = comptime<word>;
function f() returns (word) { let v: Static = 7; return v; }
