pragma solcore;

import { storage, RValueIdxAccess } from std;

enum mapping<k, v> {
    mapping(word)
}
type Table = mapping(word => word);

impl RValueIdxAccess<(Table, word), word> {
    function lookup(x: (Table, word)) returns (word) {
        return 42;
    }
}

function read(m: Table, k: word) returns (word) {
    return m[k];
}

function write(m: storage<Table>, k: word, v: word) {
    m[k] = v;
}

function ordinary(m: Table, k: word) returns (word) {
    let t: Table = mapping(0);
    t = m;
    return RValueIdxAccess.lookup((t, k));
}
