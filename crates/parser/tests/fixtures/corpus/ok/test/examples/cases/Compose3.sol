pragma solcore;

contract Compose {
    function id<a>(x: a) returns (a) {
        return x;
    }

    function apply1(f: function (word) returns (word), a: word) returns (word) {
        return f(a);
    }

    function idThenId(x: word) returns (word) {
        return id(id(x));
    }

    function main() public returns (word) {
        return apply1(idThenId, 42);
    }
}
