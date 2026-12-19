pragma solcore;
import * from std;
import * from std.dispatch;

contract UnitLocal {
    function identity() returns (()) {
        let u: ();
        return u;
    }

    function useUnit(u: ()) returns (uint256) {
        return uint256(7);
    }

    // #[() -> 7]
    function run() public returns (uint256) {
        return useUnit(identity());
    }
}
