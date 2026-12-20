pragma solcore;
import * from std;
function next(c: uint256[]) returns (uint256) {
    c[0] += 1;
    return 0;
}
function compoundTwice() returns (uint256) {
    let c: uint256[] = new uint256[](1);
    let m: uint256[] = new uint256[](1);
    m[next(c)] += 5;
    return c[0] * 100 + m[0];
}
function plainOnce() returns (uint256) {
    let c: uint256[] = new uint256[](1);
    let m: uint256[] = new uint256[](1);
    m[next(c)] = 7;
    return c[0] * 100 + m[0];
}
