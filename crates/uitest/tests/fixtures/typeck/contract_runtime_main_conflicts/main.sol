pragma solcore;

contract Method {
    function main() {}
    function f() public {}
}

contract Fallback {
    fallback() {}
    function main() {}
}

contract Both {
    function f() public {}
    function main() {}
    fallback() payable {}
}

contract PublicMethod {
    function main() public {}
    function f() public {}
}

contract PublicFallback {
    fallback() {}
    function main() public {}
}

contract PublicBoth {
    function f() public {}
    function main() public {}
    fallback() payable {}
}
