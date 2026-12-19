pragma solcore;

//~ layout: finite-nonempty
// `Ptr<t>` holds a word, not a `t`, so `Chain` names itself without
// containing itself.
enum Ptr<t> {
    Ptr(word)
}
enum Chain {
    End(word),
    Link(word, Ptr<Chain>)
}

function inspect(value: Chain) returns (word) {
    match (value) {
        case Chain.End(payload) {
            return payload;
        }
        case Chain.Link(_, Ptr(next)) {
            return next;
        }
    }
}

function main(input: word) returns (word) {
    return inspect(Chain.Link(input, Ptr(0)));
}
