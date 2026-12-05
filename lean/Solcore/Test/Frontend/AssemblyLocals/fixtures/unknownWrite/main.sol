pragma solcore;

function unknownWrite() returns (()) {
    assembly { unknown := 1 }
}
