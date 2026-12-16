pragma solcore;

// Aliases declared in a generic contract take their own arguments; the
// contract's parameter is the one of the place that uses them.
contract C<t> {
    type Amount = word;
    type Id(a) = a;
    type Own = t;

    enum Holder {
        Empty,
        Held(Id<Amount>)
    }

    function add(x: Amount, y: Id<word>) returns (Amount) {
        let r: word;
        assembly {
            r := add(x, y)
        }
        return r;
    }

    function keep(x: Own) returns (t) {
        return x;
    }

    function main() {
        let z = add(1, 2);
        assembly {
            sstore(0, z)
        }
    }
}
