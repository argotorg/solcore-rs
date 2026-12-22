import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

The Rust compiler's SAIL document for the ERC20 contract, library `main`, loads as `Sol.Main` on
`Sol.Std`. It is the driver tests' `128minierc20.sail.json`, named after `tests/e2e/128minierc20`.
-/

solcore_load_project Sol.Main from
  "../../../../../crates/driver/tests/fixtures/sail/128minierc20.sail.json"
  hash "96b28a8f29953c6d405380803c8c9cb08483f5ce77c0b701a842180b18e371ec"
