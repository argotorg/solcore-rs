import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! `Sol.Std` for the loader, evaluator and tactic tests: the document of std that the driver's
tests compare with the Rust compiler's output. A project's std comes from `std/proofs`. -/

solcore_load Sol.Std from "../../../../../crates/driver/tests/fixtures/sail/std.sail.json"
  hash "a08ab89bc2b177813829b79e53faea4534d950999f35ca839e83c7c2c0c640da"

solcore_certify Sol.Std
