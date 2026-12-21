pragma solcore;

import * from std;

contract C {
    m: mapping(word => bool);
    function f(k: word) {
        m[k] -= true;
    }
    function main() {
        return ();
    }
}
