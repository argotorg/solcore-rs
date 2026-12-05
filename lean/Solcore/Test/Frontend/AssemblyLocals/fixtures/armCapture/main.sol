pragma solcore;

enum Box { W(word) }

function captured(a: word) returns (word) {
    let res;
    match (Box.W(a)) {
        case Box.W(n) { assembly { res := n } }
    }
    return res;
}
