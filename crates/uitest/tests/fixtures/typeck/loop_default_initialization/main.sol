pragma solcore;

import * from std;
import * from std.dispatch;

contract ControlFlowLocalLifetimes {
    function loopDefaultInitialization(count: uint256) public returns (uint256) {
        let result: word = 0;
        for (let i: uint256 = uint256(0); i < count; i = i + uint256(1)) {
            let x: word;
            assembly {
                x := add(x, 1)
            }
            result = x;
        }
        return uint256(result);
    }

    function nestedDefaultInitialization(count: uint256) public returns (uint256) {
        let result: word = 0;
        for (let i: uint256 = uint256(0); i < count; i = i + uint256(1)) {
            if (i < count) {
                let x: word;
                assembly {
                    x := add(x, 1)
                }
                result = x;
            }
        }
        return uint256(result);
    }

    function loopCompositeDefault(count: uint256) public returns (uint256) {
        let result: word = 0;
        for (let i: uint256 = uint256(0); i < count; i = i + uint256(1)) {
            let value: (word, word);
            match (value) {
                case ((a, b)) {
                    result = primAddWord(a, b);
                }
            }
            value = (7, 8);
        }
        return uint256(result);
    }
}
