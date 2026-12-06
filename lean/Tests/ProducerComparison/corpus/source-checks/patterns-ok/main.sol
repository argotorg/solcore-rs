pragma solcore;
enum Token { Token }
function cases(a: Token, b: Token) returns (word) {
    match (a, b) {
        case (Token, Token) { return 1; }
        case (_, _) { return 2; }
    }
}
function fresh(c: bool, n: word) returns (word) {
    match (c, n) {
        case (true, x) { return x; }
        case (false, x) { return x; }
    }
}
