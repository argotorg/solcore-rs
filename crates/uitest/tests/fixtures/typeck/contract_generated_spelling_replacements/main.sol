pragma solcore;
import * from std;
import * from std.dispatch hiding { MethodFields, MethodElement };

trait MethodFields<t> {}
trait MethodElement<t> {}

contract C {
    function scalar(x: uint256) public {}
    function arrayInput(x: calldata<array<uint256>>) public {}
}
