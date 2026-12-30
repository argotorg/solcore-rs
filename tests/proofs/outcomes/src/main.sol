pragma solcore;

// Two contracts are byte-for-byte copies of the worked examples' sources:
// - vault.sol: examples/tutorial/src/main.sol (the tutorial's Vault);
// - minierc20.sol: examples/erc20/src/main.sol (the ERC20 example).
// registry.sol indexes a mapping from `uint256` to `address` and adds a literal to a field;
// delegation.sol indexes a mapping std's proofs have no laws for.
// guarded.sol checks an argument with a string message.
// seeded.sol has a constructor with an argument and a check.

import vault;
import minierc20;
import registry;
import delegation;
import guarded;
import seeded;
