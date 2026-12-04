import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Project.Load

/-!
# ERC20's document, loaded on std's

solcore-rs's document of the ERC20 contract (`fixtures/128minierc20.k.json`, library `main`)
as `Sol.Main`, on `Sol.Std`.
-/

solcore_load_project Sol.Main from "fixtures/128minierc20.k.json"
  hash "90f94b2375cc94077e48a4a5c7d4556b293f7e688dff9dbf86581e92f9b086ff"
