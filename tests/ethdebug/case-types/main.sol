pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;

// Enumerations of two, three and five constructors, for the tests of what the
// debug output says about a data type of several constructors. Each contract
// holds one in a field between two words of `uint256`, and has one function for
// each constructor that stores it, so that the test can read the slots that
// the code writes. `head` and `tail` show where the field's slots end.
enum Light {
    Red,
    Green
}

enum Dir {
    North,
    East,
    South
}

enum Day {
    Mon,
    Tue,
    Wed,
    Thu,
    Fri
}

contract Lights {
    head: uint256;
    light: Light;
    tail: uint256;

    function setHead() public {
        head = uint256(11);
    }
    function setTail() public {
        tail = uint256(77);
    }
    function setRed() public {
        light = Light.Red;
    }
    function setGreen() public {
        light = Light.Green;
    }
}

contract Dirs {
    head: uint256;
    dir: Dir;
    tail: uint256;

    function setHead() public {
        head = uint256(11);
    }
    function setTail() public {
        tail = uint256(77);
    }
    function setNorth() public {
        dir = Dir.North;
    }
    function setEast() public {
        dir = Dir.East;
    }
    function setSouth() public {
        dir = Dir.South;
    }
}

contract Days {
    head: uint256;
    day: Day;
    tail: uint256;

    function setHead() public {
        head = uint256(11);
    }
    function setTail() public {
        tail = uint256(77);
    }
    function setMon() public {
        day = Day.Mon;
    }
    function setTue() public {
        day = Day.Tue;
    }
    function setWed() public {
        day = Day.Wed;
    }
    function setThu() public {
        day = Day.Thu;
    }
    function setFri() public {
        day = Day.Fri;
    }
}

function weight(d: Dir) returns (uint256) {
    match (d) {
        case Dir.North {
            return uint256(1);
        }
        case Dir.East {
            return uint256(2);
        }
        case Dir.South {
            return uint256(3);
        }
    }
}

function lit(l: Light) returns (bool) {
    match (l) {
        case Light.Red {
            return false;
        }
        case Light.Green {
            return true;
        }
    }
}

// Locals and parameters of the same types: none of them has a pointer.
contract Locals {
    dir: Dir;

    function main() public returns (uint256) {
        let d: Dir = Dir.East;
        let l: Light = Light.Green;
        let n: Day = Day.Wed;
        dir = d;
        if (lit(l)) {
            return weight(d) + weight(Dir.South);
        }
        return uint256(0);
    }
}
