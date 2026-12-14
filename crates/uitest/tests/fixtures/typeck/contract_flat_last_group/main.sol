pragma solcore;
import * from std;
import * from std.dispatch;

// A tuple written in the last position of a tuple is the rest of its field
// list, so it is published flat: SC0259 warns in a public method's arguments
// and results, a constructor's arguments, a nested tuple and an array element,
// directly and through an alias. A head group, a `TupleValue` and a list of
// results are not flat and get no warning.
type PairAlias = (uint256, uint256);

contract Warn {
    constructor(x: (uint256, (uint256, uint256))) {}
    function direct(x: (uint256, (uint256, uint256))) public returns (uint256) {
        return 1;
    }
    function alias(x: (uint256, PairAlias)) public returns (uint256) {
        return 2;
    }
    function result() public returns ((uint256, PairAlias)) {
        return (1, (2, 3));
    }
    function inner(x: ((uint256, (uint256, uint256)), uint256)) public returns (uint256) {
        return 3;
    }
    function element(x: calldata<array<(uint256, (uint256, uint256))>>) public returns (uint256) {
        return 4;
    }
    function marked(x: (uint256, TupleValue<(uint256, uint256)>)) public returns (uint256) {
        return 5;
    }
    function head(x: (PairAlias, uint256)) public returns (uint256) {
        return 6;
    }
    function items() public returns (uint256, (uint256, uint256)) {
        return (1, (2, 3));
    }
    function internal(x: (uint256, (uint256, uint256))) returns (uint256) {
        return 7;
    }
}
