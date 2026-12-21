import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! `Sol.Std` for the loader, evaluator and tactic tests: the document of std that the driver's
tests compare with the Rust compiler's output. A project's std comes from `std/proofs`. -/

solcore_load Sol.Std from "../../../../../crates/driver/tests/fixtures/sail/std.sail.json"
  hash "68ed0b2f3e3d0fec930592f22a09354600498c84aa26ed7109a4ddf3dad7547c"

solcore_certify Sol.Std
