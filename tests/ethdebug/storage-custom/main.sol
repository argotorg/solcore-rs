pragma solcore;
import * from std;
import * from std.dispatch;

// Where fields are stored when the program writes its own `StorageSize`, for the
// test that runs each contract and reads the slots that the debug information
// names.

// A data type whose `StorageSize` is written by the program and is a constant:
// the fields after it are where that constant puts them.
enum Wide {
    Wide(word)
}

impl StorageSize<Wide> {
    function size(x: Proxy<Wide>) returns (word) {
        return 3 + 4;
    }
}

impl CanStore<storage<Wide>, Wide> {
    function store(r: storage<Wide>, v: Wide) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Wide(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Wide>) returns (Wide) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Wide(value);
    }
}

contract CustomSize {
    first: uint256;
    wide: Wide;
    second: uint256;
    marks: mapping(uint256 => uint256);

    function main() public returns (uint256) {
        first = uint256(1);
        wide = Wide(31);
        second = uint256(2);
        marks[uint256(3)] = uint256(33);
        return first;
    }
}

// A data type whose `StorageSize` reads storage is not a constant. The slot of
// a field after it is known when the program runs and not before, so it has no
// pointer. `count` holds 2 when the program reaches `tail`, so the size of
// `Moving` is 3 and `tail` is at slot 5.
enum Moving {
    Moving(word)
}

impl StorageSize<Moving> {
    function size(x: Proxy<Moving>) returns (word) {
        let n: word;
        assembly {
            n := sload(0)
        }
        return n + 1;
    }
}

impl CanStore<storage<Moving>, Moving> {
    function store(r: storage<Moving>, v: Moving) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Moving(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Moving>) returns (Moving) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Moving(value);
    }
}

contract NotConstant {
    count: uint256;
    before: uint256;
    moving: Moving;
    tail: uint256;
    marks: mapping(uint256 => uint256);

    function main() public returns (uint256) {
        count = uint256(2);
        before = uint256(11);
        tail = uint256(77);
        marks[uint256(5)] = uint256(88);
        return count;
    }
}

// A `StorageSize` that is a constant and that evaluation does not fold, because
// it loops: the program computes it when it runs, so the field after `looped`
// has no pointer. `after` is at slot 4.
enum Looped {
    Looped(word)
}

impl StorageSize<Looped> {
    function size(x: Proxy<Looped>) returns (word) {
        let total: word = 0;
        for (let i: word = 0; i < 3; i += 1) {
            total += 1;
        }
        return total;
    }
}

impl CanStore<storage<Looped>, Looped> {
    function store(r: storage<Looped>, v: Looped) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Looped(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Looped>) returns (Looped) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Looped(value);
    }
}

contract Loops {
    first: uint256;
    looped: Looped;
    after: uint256;

    function main() public returns (uint256) {
        first = uint256(1);
        after = uint256(5);
        return first;
    }
}

// A `StorageSize` of 2^64 puts the field after `huge` at a slot that does not
// fit the 64 bits of a pointer, so it has none.
enum Huge {
    Huge(word)
}

impl StorageSize<Huge> {
    function size(x: Proxy<Huge>) returns (word) {
        return 0x10000000000000000;
    }
}

impl CanStore<storage<Huge>, Huge> {
    function store(r: storage<Huge>, v: Huge) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Huge(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Huge>) returns (Huge) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Huge(value);
    }
}

contract Beyond {
    first: uint256;
    huge: Huge;
    after: uint256;

    function main() public returns (uint256) {
        first = uint256(1);
        after = uint256(5);
        return first;
    }
}

// Sizes add modulo 2^256 as the code adds them. `huge` is 2^64 slots and `rest`
// the rest of the 2^256, so `wrapped` is at slot 0, which fits a pointer again.
// `huge` and `rest` have no pointer.
enum Rest {
    Rest(word)
}

impl StorageSize<Rest> {
    function size(x: Proxy<Rest>) returns (word) {
        return 0 - 0x10000000000000000;
    }
}

impl CanStore<storage<Rest>, Rest> {
    function store(r: storage<Rest>, v: Rest) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Rest(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Rest>) returns (Rest) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Rest(value);
    }
}

contract Wraps {
    huge: Huge;
    rest: Rest;
    wrapped: uint256;

    function main() public returns (uint256) {
        wrapped = uint256(5);
        return wrapped;
    }
}


// A `StorageSize` that reverts when the program computes it. No code accesses
// `after`, so the program runs; the compiler does not fold the size, and the
// field after `reverting` has no pointer.
enum Reverting {
    Reverting(word)
}

impl StorageSize<Reverting> {
    function size(x: Proxy<Reverting>) returns (word) {
        assembly {
            revert(0, 0)
        }
        return 1;
    }
}

impl CanStore<storage<Reverting>, Reverting> {
    function store(r: storage<Reverting>, v: Reverting) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Reverting(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Reverting>) returns (Reverting) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Reverting(value);
    }
}


contract Reverts {
    first: uint256;
    reverting: Reverting;
    after: uint256;

    function main() public returns (uint256) {
        first = uint256(1);
        return first;
    }
}

// A `StorageSize` that is computed by a recursion 100000 calls deep. Evaluation
// at compile time runs out of its budget on it, so the field after `deep` has no
// pointer. No code accesses that field, so the program never computes the size.
function depth(n: word) returns (word) {
    if (n == 0) {
        return 0;
    }
    return depth(n - 1) + 1;
}

enum Deep {
    Deep(word)
}

impl StorageSize<Deep> {
    function size(x: Proxy<Deep>) returns (word) {
        return depth(100000);
    }
}

impl CanStore<storage<Deep>, Deep> {
    function store(r: storage<Deep>, v: Deep) returns (()) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        match (v) {
            case Deep(x) {
                value = x;
            }
        }
        assembly {
            sstore(slot, value)
        }
    }
    function load(r: storage<Deep>) returns (Deep) {
        let slot: word;
        let value: word;
        match (r) {
            case storage(x) {
                slot = x;
            }
        }
        assembly {
            value := sload(slot)
        }
        return Deep(value);
    }
}


contract Exhausts {
    first: uint256;
    deep: Deep;
    after: uint256;

    function main() public returns (uint256) {
        first = uint256(1);
        return first;
    }
}
