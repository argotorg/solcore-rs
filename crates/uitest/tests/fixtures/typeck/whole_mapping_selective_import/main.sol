pragma solcore;
import { uint256, mapping, storage, StorageSize, Proxy, CanStore, Assign, Typedef, string } from std;
import * from std.dispatch;

contract C {
    m: mapping(uint256 => mapping(uint256 => uint256));
    n: mapping(uint256 => uint256);
    function never(k: uint256) {
        m[k] = n;
    }
    function main() returns (uint256) {
        return uint256(42);
    }
}
