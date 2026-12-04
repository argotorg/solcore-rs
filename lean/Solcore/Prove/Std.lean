import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! The shipped `Sol.Std` program. Project loaders import this module for the std they share. -/

solcore_load Sol.Std from "Std/std.k.json"
  hash "cace2bc8913dd7f2192549cd1f656987347e9acba551463d421f322c790ac0f0"

solcore_certify Sol.Std
