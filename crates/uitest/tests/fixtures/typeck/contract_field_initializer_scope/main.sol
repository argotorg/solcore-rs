pragma solcore;
import * from std;
contract C {
    x: uint256 = arg;

    constructor(arg: uint256) {}
    function main() {}
}

function run(f: function () returns (word)) returns (word) {
    return f();
}

contract AssemblyScope {
    value: word = run(lam () -> word {
            assembly {
                pop(secret)
            }
            return 1;
        });
    constructor(secret: word) {
        assembly {
            pop(secret)
        }
    }
    function main() {}
}
