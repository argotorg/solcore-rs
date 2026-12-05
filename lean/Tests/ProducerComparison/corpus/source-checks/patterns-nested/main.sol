pragma solcore;

enum Box<a> {
    Box(a)
}

function tuple(values: (word, word, word)) {
    match (values) {
        case (v, v, v) {}
    }
}

function nested(value: Box<(word, word)>) {
    match (value) {
        case Box((item, item)) {}
    }
}

function columns(input: word, flag: bool) {
    match (input, flag) {
        case (x, x) {}
    }
}
