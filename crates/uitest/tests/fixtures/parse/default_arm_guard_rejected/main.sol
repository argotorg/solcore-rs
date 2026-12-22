pragma solcore;

function f(x: word) returns (word) {
    match (x) {
        case 0 {
            return 1;
        }
        default when (x > 1) {
            return 2;
        }
    }
}
