pragma solcore;

contract Id1 {

    enum Bool {
        False,
        True
    }

    function id<a>(x: a) {
        return x;
    }

    function const<a, b>(x: a, y: b) {
        return x;
    }

    function main() public {
        return const(id(42), Bool.False);
    }
}
