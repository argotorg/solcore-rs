pragma solcore;

import * from std;
import * from std.dispatch;
import { uint8 } from std.unsigned;
import * from std.Generic;
import * from std.StorageGeneric;

struct Point {
    x: uint256;
    y: uint256;
}

// #[deploy(0x) -> success]
// #[raw(0x33a369bf, label = "scalars()") -> success(0x0000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000a500000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000001234)]
// #[raw(0xfda8b909, label = "ordered()") -> success(0x000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000005)]
contract C {
    raw: word = 8;
    wide: uint256 = 17;
    narrow: uint8 = 165;
    flag: bool = true;
    owner: address = address(0x1234);
    point: Point = Point(12, 34);
    message: string = greeting();
    early: uint256 = later;
    calls: uint256;
    later: uint256 = next();

    function greeting() returns (memory<string>) {
        return "hello";
    }

    function next() returns (uint256) {
        calls = calls + 1;
        return wide + 6;
    }

    function scalars() public returns (uint256, uint256, uint8, bool, address) {
        return (uint256(raw), wide, narrow, flag, owner);
    }

    function ordered() public returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        return (point.x, point.y, early, later, calls, uint256(strlen(message)));
    }
}
