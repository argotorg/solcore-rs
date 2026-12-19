pragma solcore;

//~ specialize: loader fixture
//~ specialize: frontend SC0123

enum Box<a> {
    Box(a)
}
function main(flag: bool) returns (bool) {
    let known: word = 3;
    match (Box((known, true))) {
        case (Box((value, value))) {
            value = flag;
            return value;
        }
    }
}
