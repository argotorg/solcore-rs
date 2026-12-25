import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

The Rust compiler's SAIL document for the ERC20 contract, library `main`, loads as `Sol.Main` on
`Sol.Std`. It is the driver tests' `128minierc20.sail.json`, named after `tests/e2e/128minierc20`.
-/

solcore_load_project Sol.Main from
  "../../../../../crates/driver/tests/fixtures/sail/128minierc20.sail.json"
  hash "52258621f78195b04950f5e03a2edbdeb3857910e9fbaf5daee86f58002e5572"
