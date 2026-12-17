pragma solcore;

import * from std;
import { mapping as Table } from std;

contract C {
    m: Table<word, word>;

    function next() returns (word) {
        return 1;
    }

    function main() {
        m[next()] = next();
    }
}
