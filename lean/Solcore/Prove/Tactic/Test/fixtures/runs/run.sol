pragma solcore;

import * from std;

function inner(x: word) returns (word) { return eqWord(x, x); }

function middle(x: word) returns (word) { return inner(x); }

function outer(x: word) returns (word) { return middle(x); }

enum tag { tag(word) }

function readTag(t: tag) returns (word) {
    match (t) {
        case tag(w) { return w; }
    }
}

function callReadTag(w: word) returns (word) { return readTag(tag(w)); }

enum holder<a> { holder(word) }

function readHolder(t: holder<()>) returns (word) {
    match (t) {
        case holder(w) { return w; }
    }
}

function callReadHolder(w: word) returns (word) {
    let t: holder<()> = holder(w);
    return readHolder(t);
}
