pragma solcore;
function leaveBody() { assembly { leave } }
function enclosing(c: bool) { for (;c;) { assembly { continue } } }
function shadow() { assembly { let x := 1 { let x := x pop(x) } } }
function repeatedTarget() { assembly { function pair() -> a, b {} let x x, x := pair() } }
function repeatedCase() { assembly { switch 1 case 1 {} case 0x01 {} } }
function initFunction() { assembly { for { function f() {} } 0 {} {} } }
function guardVariable() { assembly { let x := 1 pop(memoryguard(x)) } }
function guardBoolean() { assembly { pop(memoryguard(true)) } }
function wide() { assembly { let x := 0x10000000000000000000000000000000000000000000000000000000000000000 } }
function longString() { assembly { let x := "123456789012345678901234567890123" } }
