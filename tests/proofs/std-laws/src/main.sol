pragma solcore;

// The contracts the tests load. Three modules are byte-for-byte copies of their sources:
// - ownable.sol: tests/e2e/ownable/main.sol;
// - minierc20.sol: examples/erc20/src/main.sol (solcore-lean's ERC20 example);
// - returning.sol: crates/driver/tests/fixtures/sail/returning/main.sol.
// token.sol is written for this project: a token proved with std's laws alone (StdProofsTest/Token.lean).
// rva.sol is written for this project: an `RVA` instance for `rval`'s command (StdProofsTest/Rval.lean).
// codecs.sol is written for this project: rows whose codecs ABI.lean and Selected.lean check
// (StdProofsTest/CodecRows.lean).
// derived.sol is written for this project: a one-constructor type whose derived codecs
// ABIGeneric's commands prepare (StdProofsTest/Derived.lean).

import ownable;
import minierc20;
import returning;
import token;
import rva;
import codecs;
import derived;
