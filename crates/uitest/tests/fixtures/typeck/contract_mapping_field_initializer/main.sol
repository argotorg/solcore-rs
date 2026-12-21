pragma solcore;
import * from std;

type Table = mapping(uint256 => uint256);

contract C {
    source: Table;
    direct: mapping(uint256 => uint256) = source;
    aliased: Table = source;

    function main() {}
}
