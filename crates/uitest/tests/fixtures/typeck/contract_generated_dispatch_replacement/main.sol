pragma solcore;
import * from std;
import * from std.dispatch hiding { fallback_default_implementation };

function fallback_default_implementation() {}

contract C {
    function f() public {}
}
