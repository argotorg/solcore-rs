pragma solcore;

// The contracts the tests load. Each module is a byte-for-byte copy of a contract in tests/e2e:
// - checked_arith.sol: tests/e2e/checked-arith/main.sol;
// - shift_operators.sol: tests/e2e/shift-operators/main.sol;
// - basic.sol: tests/e2e/basic/main.sol;
// - counter.sol: tests/e2e/121counter/main.sol;
// - counters.sol: tests/e2e/122counters/main.sol;
// - stack_and_storage.sol: tests/e2e/123stackAndStorage/main.sol;
// - std_word_correctness.sol: tests/e2e/std-word-correctness/main.sol;
// - unchecked_scope.sol: tests/e2e/unchecked-scope/main.sol;
// - msg_context.sol: tests/e2e/msg-context/main.sol;
// - persistent_storage.sol: tests/e2e/persistent-storage/main.sol.

import checked_arith;
import shift_operators;
import basic;
import counter;
import counters;
import stack_and_storage;
import std_word_correctness;
import unchecked_scope;
import msg_context;
import persistent_storage;
