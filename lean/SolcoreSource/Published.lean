import SolcoreSource.Checked
import Solcore.Prove.Load.SourcePrelude
import Solcore.Prove.Load.SourcePrelude.Native

/-! std as proofs name it on the native route: the source prelude as `Sol.Prelude` and the std
`SolcoreSource.Checked` checked as `Sol.Std` over it. Nothing is checked again here. -/

solcore_load_source_prelude Sol.Prelude
solcore_publish_source_std Sol.Std
