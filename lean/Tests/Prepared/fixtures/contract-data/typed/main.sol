pragma solcore;
import { Proxy } from std;
contract C<t> {
    enum Box { Box(word) }
    x: Box;
    y: word;
    function get() returns (Box) { return x; }
    function put(v: Box) { x = v; }
    function getY() returns (word) { return y; }
    function putY(v: word) { y = v; }
    function main() {}
}
