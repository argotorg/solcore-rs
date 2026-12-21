# SAIL document golden files

`ownable.sail.json` and `128minierc20.sail.json` are the respective `main.sail.json`
outputs. `returning/main.sol` is the payable fallback fixture, which the Lean library's dispatch checks also read. Its `main.sail.json` is beside it. Every entry shares
the same complete `std.sail.json`.
The CLI tests compare the files byte for byte.

The Lean library's loader tests read `std.sail.json`, `128minierc20.sail.json`,
`ownable.sail.json` and `returning/main.sail.json` in place, and two of them state a document's
hash. After regenerating the files, update the stated hashes:

```sh
python3 -B lean/scripts/document-hashes.py --write
```

`lean/Solcore/Prove/Load/Test/fixtures/from-integer/main.sail.json` depends on `std.sail.json` by
its hash. Write it again with `--emit-sail` from the `main.sol` beside it, run in that directory.

Run these commands from the repository root to regenerate the files.

```sh
set -e
for fixture in ownable 128minierc20; do
    cargo run --offline -p solcore-driver -- --std-root std --emit-sail \
        -o "target/sail-golden/$fixture" "tests/e2e/$fixture/main.sol"
done
cmp target/sail-golden/ownable/std.sail.json target/sail-golden/128minierc20/std.sail.json
cp target/sail-golden/ownable/std.sail.json crates/driver/tests/fixtures/sail/std.sail.json
for fixture in ownable 128minierc20; do
    cp "target/sail-golden/$fixture/main.sail.json" "crates/driver/tests/fixtures/sail/$fixture.sail.json"
done
returning=crates/driver/tests/fixtures/sail/returning
cargo run --offline -p solcore-driver -- --std-root std --emit-sail \
    -o target/sail-golden/returning "$returning/main.sol"
cp target/sail-golden/returning/main.sail.json "$returning/main.sail.json"
```
