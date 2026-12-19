# MiniERC20 fixtures

The two `main.sol` files match their [examples](../../../../examples/) byte for byte.
The SAIL documents are separate snapshots. Their std dependencies and hashes can differ
from the current examples. Review their consumers before updating either snapshot.
The contract members, prepared and dispatch checks read these fixtures.

- `erc20/main.sol`: [`examples/erc20/src/main.sol`](../../../../examples/erc20/src/main.sol). Its document is
  `Solcore/Prove/Load/Test/fixtures/128minierc20.sail.json`.
- `erc20-public/main.sol`: [`examples/erc20-public/src/main.sol`](../../../../examples/erc20-public/src/main.sol).
- The current example corresponding to `erc20-public/main.sail.json` is [`examples/erc20-public/proofs/.solcore/Sol/main.sail.json`](../../../../examples/erc20-public/proofs/.solcore/Sol/main.sail.json).
