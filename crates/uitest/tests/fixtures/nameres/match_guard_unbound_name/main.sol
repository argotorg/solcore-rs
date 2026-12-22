pragma solcore;

// A guard sees the arm's bindings and the enclosing scope, nothing else.
function f(x: bool) returns (bool) {
    match (x) {
        case y when (missing) {
            return y;
        }
        default {
            return false;
        }
    }
}
