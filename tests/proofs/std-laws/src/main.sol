pragma solcore;

// The contracts the tests load. Three modules are byte-for-byte copies of their sources:
// - ownable.sol: tests/e2e/ownable/main.sol;
// - minierc20.sol: examples/erc20/src/main.sol (solcore-lean's ERC20 example);
// - returning.sol: crates/driver/tests/fixtures/sail/returning/main.sol.
// p1.sol is written for this project: a token proved with std's laws alone (StdProofsTest/P1.lean).
// rva.sol is written for this project: an `RVA` instance for `rval`'s command (StdProofsTest/TRval.lean).
// codecs.sol is written for this project: rows whose codecs ABI.lean and Selected.lean check
// (StdProofsTest/CodecRows.lean).
// derived.sol is written for this project: a one-constructor type whose derived codecs
// ABIGeneric's commands prepare (StdProofsTest/TDerived.lean).

import ownable;
import minierc20;
import returning;
import p1;
import rva;
import codecs;
import derived;
