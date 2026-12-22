pragma solcore;

import * from std;

enum Option {
    None,
    Some(uint256)
}

// A guarded arm does not cover its pattern, so `Some` is not covered here.
function onlyGuarded(x: Option) returns (uint256) {
    match (x) {
        case Option.Some(v) when (v > 0) {
            return v;
        }
        case Option.None {
            return 0;
        }
    }
}

// An unguarded arm after a guarded one with the same pattern is reachable.
function guardedThenUnguarded(x: Option) returns (uint256) {
    match (x) {
        case Option.Some(v) when (v > 0) {
            return v;
        }
        case Option.Some(v) {
            return 1;
        }
        case Option.None {
            return 0;
        }
    }
}

// Without a guard, the second `Some` arm is still unreachable.
function duplicateUnguarded(x: Option) returns (uint256) {
    match (x) {
        case Option.Some(v) {
            return v;
        }
        case Option.Some(w) {
            return w;
        }
        case Option.None {
            return 0;
        }
    }
}
