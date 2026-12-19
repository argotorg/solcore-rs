pragma solcore;

function id(x: word) returns (word) {
    return x;
}

contract Answer {
    function main() returns (word) {
        return id(0);
    }
    function id(x: word) returns (word) {
        return id(x);
    }
}
