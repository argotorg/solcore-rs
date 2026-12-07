pragma solcore;
import * from std;
import * from std.dispatch;
contract Scoped {
    first: word = later;
    later: word = 17;
    called: word = seed();
    argument: word;
    constructor(later: word, seed: word) {
        argument = later;
    }
    function seed() returns (word) { return 9; }
}
