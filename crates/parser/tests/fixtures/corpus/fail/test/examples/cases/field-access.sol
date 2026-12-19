pragma solcore;

import * from std;

contract PoC {
    field: word;

    function set_x(b: bool) returns (bool) {
        field = b; // BUG: `word` shouldn't be unified with `bool`.
        return b;
    }

    function init(foo: bool) {
        field = 2;
    }

    function main() public {

    }
}
