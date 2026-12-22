pragma solcore;

import * from std;
import * from std.dispatch;

// A guarded arm runs only when its pattern matches and its guard holds. When
// the guard is false, matching continues with the next arm.
enum Version {
    Version(uint256, uint256)
}

function isNewer(v1: Version, v2: Version) returns (bool) {
    match (v1, v2) {
        case (Version(major1, _), Version(major2, _)) when (major1 > major2) {
            return true;
        }
        case (Version(major1, _), Version(major2, _)) when (major1 < major2) {
            return false;
        }
        case (Version(_, minor1), Version(_, minor2)) {
            return minor1 > minor2;
        }
    }
}

enum Option {
    None,
    Some(uint256)
}

// Several guarded arms for one constructor, then an unguarded one.
function classify(x: Option) returns (uint256) {
    match (x) {
        case Option.Some(v) when (v > 100) {
            return 3;
        }
        case Option.Some(v) when (v > 10) {
            return 2;
        }
        case Option.Some(v) {
            return 1;
        }
        case Option.None {
            return 0;
        }
    }
}

// A false guard falls through to an arm with a different pattern.
function fallThrough(x: uint256) returns (uint256) {
    match (x) {
        case 7 when (x > 100) {
            return 1;
        }
        case v when (v == 7) {
            return 2;
        }
        default {
            return 3;
        }
    }
}

// A guard can read variables from outside the match.
function above(x: uint256, limit: uint256) returns (bool) {
    match (x) {
        case v when (v > limit) {
            return true;
        }
        default {
            return false;
        }
    }
}

// A guarded arm whose body holds another guarded match.
function nested(x: Option, y: Option) returns (uint256) {
    match (x) {
        case Option.Some(a) when (a > 0) {
            match (y) {
                case Option.Some(b) when (b > a) {
                    return b - a;
                }
                default {
                    return 0;
                }
            }
        }
        default {
            return 100;
        }
    }
}

// `when` is still an ordinary name outside a match arm.
function when(when: uint256) returns (uint256) {
    return when + 1;
}

contract MatchGuards {
    // #[(2, 0, 1, 9) -> true]
    // #[(1, 9, 2, 0) -> false]
    // #[(1, 5, 1, 4) -> true]
    // #[(1, 4, 1, 5) -> false]
    // #[(1, 4, 1, 4) -> false]
    function newer(a: uint256, b: uint256, c: uint256, d: uint256) public returns (bool) {
        return isNewer(Version(a, b), Version(c, d));
    }

    // #[(500) -> 3]
    // #[(50) -> 2]
    // #[(5) -> 1]
    function classifySome(v: uint256) public returns (uint256) {
        return classify(Option.Some(v));
    }

    // #[() -> 0]
    function classifyNone() public returns (uint256) {
        return classify(Option.None);
    }

    // #[(7) -> 2]
    // #[(8) -> 3]
    function fall(x: uint256) public returns (uint256) {
        return fallThrough(x);
    }

    // #[(5, 3) -> true]
    // #[(3, 5) -> false]
    function isAbove(x: uint256, limit: uint256) public returns (bool) {
        return above(x, limit);
    }

    // #[(3, 10) -> 7]
    // #[(3, 2) -> 0]
    // #[(0, 10) -> 100]
    function nestedSome(a: uint256, b: uint256) public returns (uint256) {
        return nested(Option.Some(a), Option.Some(b));
    }

    // #[(41) -> 42]
    function plainWhen(x: uint256) public returns (uint256) {
        return when(x);
    }
}
