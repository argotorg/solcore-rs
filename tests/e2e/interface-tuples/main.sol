pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;
import { IValues } from values;

contract Values satisfies IValues {
    recorded: uint256;

    function record(p: (uint256, uint256)) public {
        match (p) {
            case (a, b) {
                recorded = a * 100 + b;
            }
        }
    }

    function label(p: (uint256, memory<string>)) public returns ((uint256, memory<string>)) {
        match (p) {
            case (n, s) {
                return (n + uint256(strlen(s)), s);
            }
        }
    }

    function shift(by: uint256, p: (uint256, memory<string>)) public returns (uint256, (uint256, memory<string>)) {
        match (p) {
            case (n, s) {
                return (by, (n + by, s));
            }
        }
    }

    // #[(3, 7) -> 307]
    function viaRecord(a: uint256, b: uint256) public returns (uint256) {
        IValues(thisAddress()).record((a, b));
        return recorded;
    }

    // #[(9) -> (13, 4)]
    function viaLabel(n: uint256) public returns (uint256, uint256) {
        match (IValues(thisAddress()).label((n, "abcd"))) {
            case (m, s) {
                return (m, uint256(strlen(s)));
            }
        }
    }

    // #[(5, 17) -> (5, 22, 3)]
    function viaShift(by: uint256, n: uint256) public returns (uint256, uint256, uint256) {
        match (IValues(thisAddress()).shift(by, (n, "abc"))) {
            case (k, (m, s)) {
                return (k, m, uint256(strlen(s)));
            }
        }
    }
}
