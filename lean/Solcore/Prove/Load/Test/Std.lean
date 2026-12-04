import Solcore.Prove.Load

/-!
# std's document, loaded

solcore-rs's document of all of std (`fixtures/std.k.json`, of its branch `prove/poc`) as
`Sol.Std`, on the prelude. This file holds the load alone, so that a file that needs the
library imports no test.
-/

solcore_load Sol.Std from "fixtures/std.k.json"
  hash "7d3c19062b23ba80f9b1e8572a6883d78c2bd719592609108f5f3aab135007bb"
