pragma solcore;

contract Compose {
    function id(x: word) returns (word) {
        return x;
    }

    function idid(x: word) returns (word) {
        return id(id(x));
    }

    function main() public returns (word) {
        return idid(42);
    }
}
