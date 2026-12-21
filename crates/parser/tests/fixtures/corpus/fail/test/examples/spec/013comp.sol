pragma solcore;

contract Compose {
    function compose<a, b, c>(f: function (b) returns (c), g: function (a) returns (b)) {
        return lam (x) {
            return f(g(x));
        };
    }

    function id<a>(x: a) {
        return x;
    }

    function idid() {
        return compose(id, id);
    }

    function main() public {
        let f = compose(id, id);
        return f(42);
    }
}
