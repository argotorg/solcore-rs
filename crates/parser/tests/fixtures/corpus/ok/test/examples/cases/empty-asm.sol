pragma solcore;

function f(x: word) returns (word) {
    match (x) {
        case 0 {
            let ret: word = 0;
            assembly {}
            return ret;
        }
        default {
            return 0;
        }
    }
}
