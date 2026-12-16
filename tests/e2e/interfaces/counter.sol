pragma solcore;

import * from std;
import * from std.external;

export { ICounter };

// Declared in its own module, so importing the name `ICounter` must bring the
// handle type, the trait and the constructor function.
interface ICounter {
    function add(x: uint256, y: uint256) returns (uint256);
    function touch(x: uint256);
    function self() returns (ICounter);
}
