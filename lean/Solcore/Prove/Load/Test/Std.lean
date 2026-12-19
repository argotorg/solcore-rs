import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! The pinned `Sol.Std` program, a fixture of the loader, evaluator and tactic tests. A project's
std comes from solcore-rs `std/proofs`. -/

solcore_load Sol.Std from "fixtures/std.sail.json"
  hash "8d4bc183679b81843d1073acefc27399b54077f0749d4590f6fc0d470d83fd74"

solcore_certify Sol.Std
