pragma solcore;

enum mapping<key, value> {
    mapping(word)
}
type Table = mapping(word => word);

contract C {
    m: Table;

    function put(k: word, v: word) {
        m[k] = v;
    }

    function get(k: word) returns (word) {
        return m[k];
    }

    function main() {
        put(1, 2);
        let x = get(1);
    }
}
