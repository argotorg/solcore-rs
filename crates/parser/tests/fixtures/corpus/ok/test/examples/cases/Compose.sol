pragma solcore;

contract Compose {
    function id(x: word) returns (word) {
        return x;
    }

    function main() public returns (word) {
        return id(id(42));
    }
}
