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
// - basic.sol: tests/e2e/basic/main.sol.
// - hashes.sol: tests/e2e/hashes/main.sol;
// - ecrecover.sol: tests/e2e/ecrecover/main.sol;
// - eip712.sol: tests/e2e/eip712/main.sol;
// - p256verify.sol: tests/e2e/p256verify/main.sol;
// - revert.sol: tests/e2e/revert/main.sol;
// - revert_raw.sol: tests/e2e/revert-raw/main.sol;
// - payable_e2e.sol: tests/e2e/payable/main.sol;
// - nonpayable_ctor.sol: tests/e2e/nonpayable-ctor/main.sol;
// - fallback_e2e.sol: tests/e2e/fallback/main.sol;
// - ownable.sol: tests/e2e/ownable/main.sol;
// - evm_word_boundaries.sol: tests/e2e/evm-word-boundaries/main.sol;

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
import hashes;
import ecrecover;
import eip712;
import p256verify;
import revert;
import revert_raw;
import payable_e2e;
import nonpayable_ctor;
import fallback_e2e;
import ownable;
import evm_word_boundaries;
