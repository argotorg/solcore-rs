# MiniERC20 proofs

From this directory run `solcore prove` with this checkout's compiler. It compiles
`src/main.sol`, regenerates the SAIL document and Lean loader under `proofs/.solcore/Sol/`,
copies the compiler's `std/proofs` to `proofs/.solcore/StdProofs/`, and builds the Lean
project. solcore-lean is the sibling checkout of this solcore-rs checkout, unless
`SOLCORE_LEAN` names it.

Import `Main` to use the five results in the `MiniERC20` namespace. `Approve`,
`Mint` and `Transfer` under `proofs/Main/` give the return value and whole EVM
state or the revert bytes. `Every` gives their every-run versions at the loaded
program. The loader certifies dispatch and body admission, so each every-run
theorem takes the same call and state assumptions as its method theorem.

For another method, add a module under `proofs/Main/` and import `Main.State`.
Use `solcore_prepare Sol.Main.main.MiniERC20.contract["name"] as Name`, state the
`Returns` or `Reverts` theorem, and run `solcore_run Name` with its arithmetic or
state facts. `Main/Regression.lean` shows this for `init`. Import the new module in
`proofs/Main.lean` to expose it and run `solcore prove` again.
