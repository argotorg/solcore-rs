pragma solcore;
import * from std;

contract Token {
    function approve(spender: word, amount: word) returns (word) {
        return spender + amount;
    }

    function main() returns (word) {
        let seed: word;
        assembly {
            seed := callvalue()
        }
        let granted: word = approve(seed, 2);
        if (granted == 4) {
            assembly {
                approve(0, 0, 3)
            }
        }
        return granted;
    }
}
