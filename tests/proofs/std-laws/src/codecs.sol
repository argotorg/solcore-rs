pragma solcore;

// Written for proofs/StdProofsTest/CodecRows.lean: public rows of the two shapes that ABI.lean and
// Selected.lean check through a row's codec, (address, uint256) -> bool and
// (address, address, uint256) -> bool. The checks hold for any callback, so the bodies are trivial.
import * from std;
// std.dispatch routes each call to the matching public function.
import * from std.dispatch;

contract Codecs {
    function approve(usr: address, amt: uint256) public returns (bool) {
        return true;
    }

    function transferFrom(src: address, dst: address, amt: uint256) public returns (bool) {
        return true;
    }
}
