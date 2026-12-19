pragma solcore;

contract Unit {
    function one(x: ()) returns (word) {
        return 1;
    }

    function unitVal() {
        return ();
    }

    function unitMatch(x: ()) returns (word) {
        match (x) {
            case () {
                return 1;
            }
        }
    }

    function foo(x: word) {
        return ();
    }

    function main() public returns (word) {
        return unitMatch(foo(one(unitVal())));
    }
}

trait Def<a> {
    function def() returns (a);
}

impl Def<()> {
    function def() {
        return ();
    }
}
