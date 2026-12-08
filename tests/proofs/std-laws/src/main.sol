pragma solcore;

// The three contracts the entry tests load. Each module is a byte-for-byte copy of its source:
// - ownable.sol: tests/e2e/ownable/main.sol;
// - minierc20.sol: examples/erc20/src/main.sol (solcore-lean's ERC20 example);
// - returning.sol: crates/driver/tests/fixtures/sail/returning/main.sol.

import ownable;
import minierc20;
import returning;
