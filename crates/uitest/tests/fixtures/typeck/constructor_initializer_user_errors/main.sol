pragma solcore;

import * from std;

contract C {
    value: word = 1;

    constructor(seed: word) {
        let x: word;
        value = x;
        assembly {
            unknown := seed
        }
    }

    function main() {}
}
