/-!
# The digests of std's integer modules

Generated from `std/` by `scripts/standard-modules.py --write`.
Run `scripts/standard-modules.py --check` to check the digests.
-/

set_option autoImplicit false

namespace Solcore.Frontend

/-- Std's integer modules: each path under the std root, in load order, with the
hexadecimal SHA-256 of its bytes. -/
def standardSourceDigests : List (String × String) :=
  [("std.sol",
     "1fbb183355d348168bab525f0f66cbe73c992e6ef24c35fd2b0e4ca4b5634621"),
   ("unsigned.sol",
     "bc2b8b47e0a34f5b77ca20611fc0f81d54e73533b1a1f8ae16792023cb882f64"),
   ("signed.sol",
     "4073e9230f44c4979c31f7dd5e5558fc75150315b7603dc85b4729d6e0d6acc4"),
   ("unchecked/unsigned.sol",
     "c57eee1dee4613eced9a1556f83605e20d177e5433b1edef71e85037bdb51233"),
   ("unchecked/signed.sol",
     "a164736ee0441ce1d80d73e9fbd21f52814e886ec40f95dc1807265c6cc066d4")]

end Solcore.Frontend
