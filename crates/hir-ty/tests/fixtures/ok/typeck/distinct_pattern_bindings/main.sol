pragma solcore;

enum Box<a> {
    Box(a)
}
enum tag {
    tag
}

function nested(value: Box<(word, word)>, flag: bool) returns (word) {
    match (value, flag) {
        case (Box((x, y)), true) {
            return x;
        }
        case (Box((x, y)), false) {
            return y;
        }
    }
}

function wildcards(x: word, y: word) {
    match (x, y) {
        case (_, _) {}
    }
}

function constructors(a: tag, b: tag, x: bool, y: bool) {
    match (a, b, x, y) {
        case (tag, tag, true, true) {}
        default {}
    }
}
