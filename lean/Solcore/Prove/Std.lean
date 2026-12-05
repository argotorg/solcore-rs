import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! The shipped `Sol.Std` program. Project loaders import this module for the std they share. -/

solcore_load Sol.Std from "Std/std.sail.json"
  hash "8d4bc183679b81843d1073acefc27399b54077f0749d4590f6fc0d470d83fd74"

solcore_certify Sol.Std
