pragma solcore;

import * from std;
import * from std.dispatch;
import { mload, mstore } from std.opcodes;

// A rose tree: each node holds a value and the array of its children. The
// children are behind `memory`, whose value is a pointer, not the child, so
// `Rose` does not contain itself and has a finite layout.
enum Rose {
    Rose(uint256, memory<DynArray<memory<Rose>>>)
}

// Writes a node to memory as two words: its value and its children's array.
function box(node: Rose) returns (memory<Rose>) {
    match (node) {
        case Rose(value, children) {
            let ptr: word = allocate_memory(64);
            mstore(ptr, Typedef.rep(value));
            mstore(ptr + 32, Typedef.rep(children));
            return Typedef.abs(ptr);
        }
    }
}

// Reads back a node that `box` wrote.
function unbox(ptr: memory<Rose>) returns (Rose) {
    let at: word = Typedef.rep(ptr);
    return Rose(Typedef.abs(mload(at)), Typedef.abs(mload(at + 32)));
}

function leaf(value: uint256) returns (memory<Rose>) {
    return box(Rose(value, newArray(uint256(0))));
}

// `root` with the children `left`, a leaf, and `right`, which has one leaf
// child holding `left`.
function sample(root: uint256, left: uint256, right: uint256) returns (Rose) {
    let grandchildren: memory<DynArray<memory<Rose>>> = newArray(uint256(1));
    grandchildren[uint256(0)] = leaf(left);
    let children: memory<DynArray<memory<Rose>>> = newArray(uint256(2));
    children[uint256(0)] = leaf(left);
    children[uint256(1)] = box(Rose(right, grandchildren));
    return Rose(root, children);
}

function total(node: Rose) returns (uint256) {
    match (node) {
        case Rose(value, children) {
            let sum: uint256 = value;
            for (let i: uint256 = uint256(0); i < Length.length(children); i = i + uint256(1)) {
                sum = sum + total(unbox(children[i]));
            }
            return sum;
        }
    }
}

function count(node: Rose) returns (uint256) {
    match (node) {
        case Rose(_, children) {
            let nodes: uint256 = uint256(1);
            for (let i: uint256 = uint256(0); i < Length.length(children); i = i + uint256(1)) {
                nodes = nodes + count(unbox(children[i]));
            }
            return nodes;
        }
    }
}

function depth(node: Rose) returns (uint256) {
    match (node) {
        case Rose(_, children) {
            let deepest: uint256 = uint256(0);
            for (let i: uint256 = uint256(0); i < Length.length(children); i = i + uint256(1)) {
                let below: uint256 = depth(unbox(children[i]));
                if (below > deepest) {
                    deepest = below;
                }
            }
            return deepest + uint256(1);
        }
    }
}

contract Trees {
    // #[(1, 2, 3) -> 8]
    // #[(10, 0, 5) -> 15]
    function sum(root: uint256, left: uint256, right: uint256) public returns (uint256) {
        return total(sample(root, left, right));
    }

    // #[(1, 2, 3) -> 4]
    function nodes(root: uint256, left: uint256, right: uint256) public returns (uint256) {
        return count(sample(root, left, right));
    }

    // #[(1, 2, 3) -> 3]
    function height(root: uint256, left: uint256, right: uint256) public returns (uint256) {
        return depth(sample(root, left, right));
    }

    // A node read back through `memory` is the node that was written.
    // #[(7, 9) -> 16]
    function roundTrip(value: uint256, child: uint256) public returns (uint256) {
        let children: memory<DynArray<memory<Rose>>> = newArray(uint256(1));
        children[uint256(0)] = leaf(child);
        return total(unbox(box(Rose(value, children))));
    }
}
