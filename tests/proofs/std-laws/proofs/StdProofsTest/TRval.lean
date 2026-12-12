import StdProofs
import Sol.Main

/-! `rval` at this project's `RVA` instance (`src/rva.sol`): `Box(v)`'s `acc` returns `v`, so
`rval(Box(v))` returns `v` through `solcore_rval`'s law. -/

namespace Solcore.Prove.StdProofsTest.TRval
open StdLaws Tactic SourceSemantics Dynamic Eval
open Core (Word)

local notation "boxTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.rva.Box.id)

/-- `Box(v)` as a body builds it. -/
noncomputable abbrev boxValue (v : Word) : Value :=
  .constructed ⟨⟨Sol.Main.rva.Box.id, 0⟩, [], [uintTy], boxTy⟩ [uintValue v]

solcore_prepare Sol.Main.rva.«impl#RVA<Box,uint256>».acc.definition as BoxAcc
solcore_data BoxAcc.member : TraitEvidence := implEvidence Sol.Main.rva.«impl#RVA<Box,uint256>».signature [] []

/-- The instance's `acc(Box(v))` returns `v`. -/
theorem BoxAcc.law {p : Program} (_ext : Sol.Main.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (invokeBody p (BoxAcc.body p) BoxAcc.evidence [boxValue v]) h (.ok (uintValue v)) h.evm := by
  solcore_run BoxAcc

solcore_rval BoxAcc at boxTy, uintTy as BoxRval in Sol.Main.program

/-- `rval(Box(v))` returns `v`. -/
theorem rval_box {p : Program} (ext : Sol.Main.program.Extends p) (v : Word) (h : Heap) :
    CallOutcome (invokeBody p (BoxRval.body p) BoxRval.evidence [boxValue v]) h (.ok (uintValue v)) h.evm :=
  BoxRval.law ext _ h _ _ (fun cells => BoxAcc.law ext v ⟨cells, h.evm⟩)

#print axioms rval_box

end Solcore.Prove.StdProofsTest.TRval
