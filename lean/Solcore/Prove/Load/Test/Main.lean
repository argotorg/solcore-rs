import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

solcore-rs's document of the ERC20 contract (`fixtures/128minierc20.sail.json`, library `main`)
as `Sol.Main`, on `Sol.Std`. The file is named after the source's upstream test,
solcore-rs `tests/e2e/128minierc20`.
-/

solcore_load_project Sol.Main from "fixtures/128minierc20.sail.json"
  hash "3dda22c301598d30bdbc1f504dda000564b6c82a3dc44c45cc43f62c7ff56b15"
