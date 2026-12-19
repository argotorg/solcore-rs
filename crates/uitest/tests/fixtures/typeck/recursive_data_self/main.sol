pragma solcore;

import * from std;
import * from std.dispatch;

enum List {
    Nil,
    Cons(word, List)
}

struct Node {
    value: word;
    next: Node;
}

// Holds a recursive type without lying on a cycle: no diagnostic of its own.
enum Holder {
    Holder(List)
}

contract Chains {
    enum Chain {
        End,
        Link(word, Chain)
    }
}
