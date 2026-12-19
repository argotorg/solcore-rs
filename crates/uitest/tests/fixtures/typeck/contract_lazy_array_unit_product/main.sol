pragma solcore;
import * from std;
import * from std.dispatch;

contract C {
    function f(x: calldata<array<(uint256, ())>>) public {}
}

contract MemoryUnit {
    function g(x: memory<DynArray<()>>) public {}
}
