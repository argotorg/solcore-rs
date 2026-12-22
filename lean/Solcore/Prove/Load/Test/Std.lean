import Solcore.Prove.Load
import Solcore.Prove.Load.Admission

/-! `Sol.Std` for the loader, evaluator and tactic tests: the document of std that the driver's
tests compare with the Rust compiler's output. A project's std comes from `std/proofs`. -/

solcore_load Sol.Std from "../../../../../crates/driver/tests/fixtures/sail/std.sail.json"
  hash "da5207c1ad245f2dc3f314ac7b8d1edd1aa15ef8115a714550950220509b0725"

solcore_certify Sol.Std
