import Solcore.Prove.Load

/-!
# std's document, loaded

solcore-rs's document of all of std (`fixtures/std.k.json`, of its branch `prove/poc`) as
`Sol.Std`, on the prelude. This file holds the load alone, so that a file that needs the
library imports no test.
-/

solcore_load Sol.Std from "fixtures/std.k.json"
  hash "cace2bc8913dd7f2192549cd1f656987347e9acba551463d421f322c790ac0f0"
