pragma solcore;
import * from std;
contract C {
    enum Key { K(word) }
    xs: mapping(Key => word);
    z: word;
    function get() returns (word) { return z; }
    function main() {}
}
