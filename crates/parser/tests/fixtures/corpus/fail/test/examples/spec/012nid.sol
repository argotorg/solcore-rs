pragma solcore;

contract Id1 {
    function id<a>(x: a) {
        return x;
    }

    function nid() {
        return id;
    }

    function const<a, b>(x: a, y: b) {
        return x;
    }

    function main() public {
        return const(nid(42), id(1));
    }
}
