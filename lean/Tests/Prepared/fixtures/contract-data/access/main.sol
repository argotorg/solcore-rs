pragma solcore;
import * from std;
contract C<t> {
    enum Key { K(word) }
    xs: mapping(Key => word);
    z: word = 7;
    function get() returns (word) { return z; }
    function put(v: word) { z = v; }
    function via() returns (word) { return get(); }
    function shadow(z: word) returns (word) { return z; }
    function main() {}
}
