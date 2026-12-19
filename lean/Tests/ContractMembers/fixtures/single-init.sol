pragma solcore;
import * from std;
import * from std.dispatch;
contract DefaultInit {
    value: word = 17;
}
contract Shadow {
    value: word = seed();
    constructor(seed: word) {}
    function seed() returns (word) { return 9; }
}
contract Typed {
    value: uint256 = 17;
}
contract Wrapped {
    value: uint256 = uint256(17);
}
