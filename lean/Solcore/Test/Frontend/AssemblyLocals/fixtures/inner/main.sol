pragma solcore;
function f() returns (()) { assembly { let x := 1 { let x := x } } }
