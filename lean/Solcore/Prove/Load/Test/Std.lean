import Solcore.Prove.Load

/-!
# std's document, loaded

The prototype's document of std (`fixtures/std.k.json`) as `Sol.Std`. This file holds the
load alone, so that a file that needs the library imports no test.
-/

solcore_load Sol.Std from "fixtures/std.k.json"
  hash "611109e5b6bbe05fb50d10d9323561318a46af19af8761e32bda24f063d30e72"
