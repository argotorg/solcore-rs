pragma solcore;

function outOfScope() returns (()) { { let x: word; } assembly { pop(x) } }
