pragma solcore;

enum Tag<t> { Only }
enum Box { W(word) }

function opcode(a: word, b: word) returns (word) {
    let res;
    assembly { res := add(a, b) }
    return res;
}

function matched(a: word) returns (word) {
    let size;
    match (Box.W(a)) {
        case Box.W(n) { size = n; }
    }
    return size;
}

function singleton() returns (Tag<word>) {
    let proxy: Tag<word>;
    return proxy;
}

function shadow(a: word) returns (word) {
    let res;
    assembly {
        let a := add(a, 1)
        res := twice(a)
        function twice(n) -> r { r := add(n, n) }
    }
    return res;
}

function gap(a: word, skip: bool) returns (word) {
    { let gone: word = a; }
    let res;
    assembly { res := add(a, 1) sstore(0, res) }
    return res;
}

function halted(a: word) returns (()) {
    assembly { mstore(0, a) revert(0, 32) }
}

function unread() returns (word) {
    let res: word;
    return res;
}

function unreadAsm() returns (word) {
    let res;
    assembly { res := add(res, 1) }
    return res;
}

function inferredProxy() returns (Tag<word>) {
    let tag;
    return tag;
}

function lateWord(a: word) returns (word) {
    let pending;
    let res;
    assembly { res := a }
    pending = res;
    return pending;
}

function lateBool(a: word) returns (word) {
    let pending;
    let res;
    assembly { res := a }
    pending = true;
    return res;
}

function stopWord() returns (word) {
    assembly { stop() }
}
