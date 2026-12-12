import StdProofs.UnitDispatch

/-! `grow` (memory's active extent after a read) leaves storage as it was. -/

namespace Solcore.Prove.StdLaws
open UnitABI

theorem storage_after_grow (s : Evm.State) (n : Nat) : (grow s n).storage = s.storage := rfl

end Solcore.Prove.StdLaws
