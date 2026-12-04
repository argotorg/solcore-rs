import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! The shipped `Sol.Std` program. Project loaders import this module for the std they share. -/

solcore_load Sol.Std from "Std/std.k.json"
  hash "4c5d09ee1c9aca71d3e71004063ec31542444b15d0016424829db1b848c9e461"

solcore_certify Sol.Std
