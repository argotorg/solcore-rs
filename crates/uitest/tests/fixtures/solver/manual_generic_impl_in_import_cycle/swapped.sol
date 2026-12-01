pragma solcore;

import * from std;
import * from std.Generic;
import { S } from main;

// This module imports the module of `S` and is imported by it, so the impl
// may live here.
impl Generic<S, (uint256, uint256)> {
    function from(x: S) returns ((uint256, uint256)) {
        match (x) {
            case S(a, b) {
                return (b, a);
            }
        }
    }
    function to(r: (uint256, uint256)) returns (S) {
        match (r) {
            case (b, a) {
                return S(a, b);
            }
        }
    }
}
