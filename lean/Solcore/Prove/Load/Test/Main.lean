import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

The Rust compiler's SAIL document for the ERC20 contract (`fixtures/128minierc20.sail.json`,
library `main`) loads as `Sol.Main` on `Sol.Std`. The file takes its name from
`tests/e2e/128minierc20`.
-/

solcore_load_project Sol.Main from "fixtures/128minierc20.sail.json"
  hash "3dda22c301598d30bdbc1f504dda000564b6c82a3dc44c45cc43f62c7ff56b15"
