pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.StorageGeneric;
import { uint8 } from std.unsigned;

// Data types for the test of the type descriptions. The tests describe some of
// them by name, and the contract `Wide` below holds the others as fields.
enum Shape {
    Dot(uint256),
    Seg(uint256, uint256),
    Nothing
}

enum Pair<a, b> {
    Pair(a, b)
}

enum List<a> {
    Nil,
    Cons(a, List<a>)
}

enum Never {}

struct Point {
    x: word;
    y: word;
}

contract Types {
    small: uint8;
    flag: bool;
    owner: address;
    hash: bytes32;
    text: memory<string>;
    nested: mapping(address => mapping(word => bool));
    words: word[];

    function main() public returns (uint256) {
        return uint256(0);
    }
}

// Where storage fields are known to be: after fields of known size only.
contract Early {
    a: uint256;
    b: string;
    c: bytes32;
    d: memory<string>;
    e: mapping(uint256 => address);
    f: mapping(address => mapping(word => bool));
    g: mapping(string => uint256);
    h: address;

    function main() public returns (uint256) {
        a = uint256(1);
        c = bytes32(3);
        h = address(8);
        return uint256(0);
    }
}

// A bool is one slot, like the integer types, so the fields after it have a known
// slot.
contract AfterBool {
    a: word;
    b: bool;
    c: uint256;
    d: mapping(word => word);

    function main() public returns (uint256) {
        a = 1;
        c = uint256(3);
        return uint256(0);
    }
}

// A `()` field is one slot in Hull and none in std, so the slot of a later field
// depends on which of the two places it.
contract AfterUnit {
    v: word;
    u: ();
    w: word;

    function main() public returns (uint256) {
        v = 3;
        w = 7;
        return uint256(0);
    }
}

// Data types of three or more constructors: without a payload, with one field,
// with several, and holding another such type.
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

enum Quad {
    Empty,
    One(uint256),
    Two(uint256, bool),
    Held(Dir, Day, uint256)
}

// A type of three constructors that holds itself.
enum Tree {
    Leaf,
    Node(Tree, Tree),
    Pending(Tree)
}

// A type of three constructors whose first case needs an entry of its own in the
// type table (two fields) and whose last two take a type argument each.
enum Choice<a, b> {
    First(Dir, uint256),
    Second(a),
    Third(b)
}

struct Holder {
    d: Dir;
    n: uint256;
}

// Fields of those types, and types that contain them: a struct, a tuple, a
// mapping value.
contract Wide {
    dir: Dir;
    day: Day;
    quad: Quad;
    holder: Holder;
    pair: (Dir, uint256);
    table: mapping(address => Dir);

    function main() public returns (uint256) {
        dir = Dir.South;
        return uint256(0);
    }
}
