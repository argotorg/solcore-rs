pragma solcore;

// The contracts the tests load. Each module is a byte-for-byte copy of a contract in tests/e2e:
// - checked_arith.sol: tests/e2e/checked-arith/main.sol;
// - shift_operators.sol: tests/e2e/shift-operators/main.sol;
// - basic.sol: tests/e2e/basic/main.sol.

import checked_arith;
import shift_operators;
import basic;
