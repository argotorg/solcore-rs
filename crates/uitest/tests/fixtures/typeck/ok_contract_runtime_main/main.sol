pragma solcore;
import * from std;
import * from std.dispatch;

contract Alone {
    function main() {}
}

contract WithConstructor {
    constructor() {}
    function main() {}
}

contract WithHelper {
    function helper() returns (word) {
        return 7;
    }
    function main() returns (word) {
        return helper();
    }
}

contract PublicMain {
    function main() public {}
    function f() {}
}

contract PublicAlone {
    function main() public {}
}

contract PublicWithConstructor {
    constructor() {}
    function main() public {}
}
