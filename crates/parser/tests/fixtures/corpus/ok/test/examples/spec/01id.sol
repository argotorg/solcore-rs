pragma solcore;

contract Id1 {

    enum Bool {
        False,
        True
    }

    function id(x: word) returns (word) {
        return x;
    }

    function const(x: word, y: Bool) returns (word) {
        return x;
    }

    function main() public returns (word) {
        return const(id(42), Bool.False);
    }
}
