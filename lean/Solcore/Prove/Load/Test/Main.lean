import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

solcore-rs's document of the ERC20 contract (`fixtures/128minierc20.k.json`, library `main`)
as `Sol.Main`, on `Sol.Std`.
-/

solcore_load_project Sol.Main from "fixtures/128minierc20.k.json"
  hash "1a8fe76be806f3e7fd93ca02e6a713a6ec7d0554314ab76b4ba4e5f2245c3dbe"
