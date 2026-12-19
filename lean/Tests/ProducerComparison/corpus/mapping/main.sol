pragma solcore;
import * from std;
import * from std.dispatch;
function nextKey() returns (uint256) {
    assembly { sstore(37, add(sload(37), 1)) }
    return uint256(0);
}
contract Count {
    values: mapping(uint256 => uint256);
    function bump() returns (word) {
        values[nextKey()] += uint256(5);
        let n: word;
        assembly { n := sload(37) }
        return n;
    }
}
