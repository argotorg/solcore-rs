pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;

import { Generic } from std.Generic;
import { ABIDeriving } from std.ABIGeneric;
import { ABIAttribs } from std;

enum Ptr<t> {
    Ptr(word)
}

// `Ptr` gets this impl instead of a derived one, which it would overlap.
pragma no-generic-instance-for Ptr;
impl<t> ABIAttribs<Ptr<t>> {}

pragma no-generic-instance-for Excluded;
enum Eligible {
    Eligible(word)
}
enum Excluded {
    Excluded(word)
}
enum Manual {
    Manual(word)
}
// `Ptr<t>` holds a word, so `Recursive` names itself without containing
// itself; its Generic representation still mentions it.
enum Recursive {
    Recursive(Ptr<Recursive>)
}
impl Generic<Manual, word> {}
