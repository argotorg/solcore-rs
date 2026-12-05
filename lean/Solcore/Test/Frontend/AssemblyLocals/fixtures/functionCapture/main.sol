pragma solcore;

function functionCapture(x: word) returns (()) { assembly { function f() -> r { r := x } } }
