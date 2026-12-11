pragma solcore;

// The contracts the tests load. Each module is a byte-for-byte copy of a contract in tests/e2e:
// - checked_arith.sol: tests/e2e/checked-arith/main.sol;
// - shift_operators.sol: tests/e2e/shift-operators/main.sol;
// - basic.sol: tests/e2e/basic/main.sol;
// - abi_boundaries.sol: tests/e2e/abi-boundaries/main.sol;
// - abi_sum_roundtrip.sol: tests/e2e/abi-sum-roundtrip/main.sol;
// - abi_tuple_selector.sol: tests/e2e/abi-tuple-selector/main.sol;
// - abi_tuple_wire.sol: tests/e2e/abi-tuple-wire/main.sol;
// - abi_method_fields.sol: tests/e2e/abi-method-fields/main.sol;
// - generic_sum.sol: tests/e2e/generic-sum/main.sol;
// - generic_product.sol: tests/e2e/generic-product/main.sol;
// - abi_encode_types.sol: tests/e2e/abi-encode-types/main.sol;
// - abi_input_bounds.sol: tests/e2e/abi-input-bounds/main.sol;
// - abi_word_memory.sol: tests/e2e/abi-word-memory/main.sol;
// - abi_dyn_sum.sol: tests/e2e/abi-dyn-sum/main.sol.

import checked_arith;
import shift_operators;
import basic;
import abi_boundaries;
import abi_sum_roundtrip;
import abi_tuple_selector;
import abi_tuple_wire;
import abi_method_fields;
import generic_sum;
import generic_product;
import abi_encode_types;
import abi_input_bounds;
import abi_word_memory;
import abi_dyn_sum;
