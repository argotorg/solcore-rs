import StdProofs
import Sol.Main

/-! composition/engine, the module `engine` of `Sol.Main`: the vaults' two transaction contexts, four
fee policies and `settle` at the three bindings Vaults uses, each law one `solcore_run`. `Direct`'s
originator is the caller; `Signed`'s is `ecrecover`'s address, whose STATICCALL to precompile 1
replies with the outside's answer, so its laws take std's `ecrecoverReply` and `ecrecoverSigner`
as premises, one law per outcome. `BasisFee`'s `*` and `/` and `FlatFee`'s `-` are std's checked
operators. -/

namespace Solcore.Prove.VaultsTest.Engine
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary nominalWord)

local notation "engineTy" id => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration id)
local notation "directTy" => engineTy Sol.Main.engine.Direct.id
local notation "signedTy" => engineTy Sol.Main.engine.Signed.id
local notation "noFeeTy" => engineTy Sol.Main.engine.NoFee.id
local notation "basisTy" => engineTy Sol.Main.engine.BasisFee.id
local notation "flatTy" => engineTy Sol.Main.engine.FlatFee.id
local notation "stackedTy" =>
  TypeSystem.Ty.application (TypeSystem.Ty.application (engineTy Sol.Main.engine.Stacked.id) basisTy) flatTy
local notation "bytes32Ty" => engineTy Sol.Std.std.bytes32.id
local notation "directContext" => implEvidence Sol.Main.engine.«impl#TxnContext<Direct>».signature [] []
local notation "basisPolicy" => implEvidence Sol.Main.engine.«impl#FeePolicy<BasisFee>».signature [] []
local notation "flatPolicy" => implEvidence Sol.Main.engine.«impl#FeePolicy<FlatFee>».signature [] []

solcore_prepare Sol.Main.engine.«impl#TxnContext<Direct>».originator.definition as DirectOriginator
solcore_prepare Sol.Main.engine.«impl#TxnContext<Signed>».originator.definition as SignedOriginator
solcore_prepare Sol.Main.engine.«impl#FeePolicy<NoFee>».afterFee.definition as NoFeeAfter
solcore_prepare Sol.Main.engine.«impl#FeePolicy<BasisFee>».afterFee.definition as BasisAfter
solcore_prepare Sol.Main.engine.«impl#FeePolicy<FlatFee>».afterFee.definition as FlatAfter
solcore_prepare Sol.Main.engine.«impl#FeePolicy<Stacked($0,$1)>».afterFee.definition as StackedAfter
  at [basisTy, flatTy] with evidenceDictionary [basisPolicy, flatPolicy]
solcore_prepare Sol.Main.engine.settle.definition as SettleDirect at [directTy, noFeeTy]
  with evidenceDictionary [directContext, implEvidence Sol.Main.engine.«impl#FeePolicy<NoFee>».signature [] []]
solcore_prepare Sol.Main.engine.settle.definition as SettlePremium at [directTy, stackedTy]
  with evidenceDictionary [directContext,
    implEvidence Sol.Main.engine.«impl#FeePolicy<Stacked($0,$1)>».signature [basisTy, flatTy]
      [basisPolicy, flatPolicy]]
solcore_prepare Sol.Main.engine.settle.definition as SettleSigned at [signedTy, flatTy]
  with evidenceDictionary [implEvidence Sol.Main.engine.«impl#TxnContext<Signed>».signature [] [], flatPolicy]

/-! The engine's values as a body builds them. -/

noncomputable abbrev directValue : Value :=
  .constructed ⟨⟨Sol.Main.engine.Direct.id, 0⟩, [], [], directTy⟩ []
noncomputable abbrev noFeeValue : Value :=
  .constructed ⟨⟨Sol.Main.engine.NoFee.id, 0⟩, [], [], noFeeTy⟩ []

noncomputable abbrev basisValue (bps : Word) : Value :=
  .constructed ⟨⟨Sol.Main.engine.BasisFee.id, 0⟩, [], [uintTy], basisTy⟩ [uintValue bps]
noncomputable abbrev flatValue (fee : Word) : Value :=
  .constructed ⟨⟨Sol.Main.engine.FlatFee.id, 0⟩, [], [uintTy], flatTy⟩ [uintValue fee]
noncomputable abbrev stackedValue (first second : Value) : Value :=
  .constructed ⟨⟨Sol.Main.engine.Stacked.id, 0⟩,
    [(⟨Sol.Main.engine.Stacked.id, 0⟩, basisTy), (⟨Sol.Main.engine.Stacked.id, 1⟩, flatTy)],
    [basisTy, flatTy], stackedTy⟩ [first, second]

noncomputable abbrev signedValue (digest v r sig : Word) : Value :=
  .constructed ⟨⟨Sol.Main.engine.Signed.id, 0⟩, [], [bytes32Ty, uintTy, bytes32Ty, bytes32Ty], signedTy⟩
    [nominalWord Sol.Std.std.bytes32.id digest, uintValue v, nominalWord Sol.Std.std.bytes32.id r,
      nominalWord Sol.Std.std.bytes32.id sig]

/-- `BasisFee(bps)`'s credit: the amount less `amount * bps / 10000`. -/
def basisAfter (bps amount : Word) : Word :=
  amount.sub ((amount.mul bps).udiv (Word.ofNatModulo 10000))

/-- `FlatFee(fee)`'s credit: the amount less the fee, or nothing when the fee is not below it. -/
def flatAfter (fee amount : Word) : Word :=
  if amount > fee then amount.sub fee else Word.zero

/-- The fee in basis points is at most the amount when `bps ≤ 10000` and the product fits. -/
theorem basis_le (bps amount : Word) (small : bps.val ≤ 10000) (fits : MulFits amount bps Word.maximum) :
    SubFits amount ((amount.mul bps).udiv (Word.ofNatModulo 10000)) := by
  show (amount.mul bps).udiv (Word.ofNatModulo 10000) ≤ amount
  have wrap : (amount.mul bps).val = amount.val * bps.val :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits (Fin.isLt _))
  show ((amount.mul bps).udiv (Word.ofNatModulo 10000)).val ≤ amount.val
  rw [Word.udiv, ite_eq_right (by decide), Fin.div_val, wrap, show (Word.ofNatModulo 10000).val = 10000 from rfl]
  calc amount.val * bps.val / 10000 ≤ amount.val * 10000 / 10000 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ small)
    _ = amount.val := Nat.mul_div_cancel _ (by decide)

/-- `FlatFee`'s credit is at most the amount. -/
theorem flat_le (fee amount : Word) : SubFits amount (flatAfter fee amount) := by
  unfold flatAfter
  split
  · rename_i more
    show (amount.sub fee).val ≤ amount.val
    rw [Word.sub, (Fin.coe_sub_iff_le).mpr (Fin.le_of_lt more)]
    omega
  · exact Nat.zero_le _

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `Direct`'s originator is the caller. -/
@[solcore_law] theorem directOriginator_law (h : Heap) :
    CallOutcome (invokeBody p (DirectOriginator.body p) [] [directValue]) h
      (.ok (addressValue (Evm.caller h.evm))) h.evm := by
  solcore_run DirectOriginator

/-- `NoFee` credits the whole amount. -/
@[solcore_law] theorem noFee_law (amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (NoFeeAfter.body p) [] [noFeeValue, uintValue amount]) h
      (.ok (uintValue amount)) h.evm := by
  solcore_run NoFeeAfter

/-- `settle` at `Direct` and `NoFee` (VaultDirect): the caller and the amount. -/
@[solcore_law] theorem settleDirect_law (amount : Word) (h : Heap) :
    CallOutcome (applyFunction p SettleDirect.instantiation SettleDirect.evidence
      [directValue, noFeeValue, uintValue amount]) h
      (.ok ((addressValue (Evm.caller h.evm)).product (uintValue amount))) h.evm := by
  solcore_run SettleDirect

/-- `BasisFee(bps)` credits `basisAfter`, when `bps ≤ 10000` and the checked product fits. -/
@[solcore_law] theorem basis_law (bps amount : Word) (h : Heap) (small : bps.val ≤ 10000)
    (fits : MulFits amount bps Word.maximum) :
    CallOutcome (invokeBody p (BasisAfter.body p) [] [basisValue bps, uintValue amount]) h
      (.ok (uintValue (basisAfter bps amount))) h.evm := by
  have sub := basis_le bps amount small fits
  have ten : Word.ofNatModulo 10000 ≠ Word.zero := by decide
  solcore_run BasisAfter [basisAfter, fits, sub, ten, uint_constructed, StdLaws.checkedResult, checkedState,
    divCheckedResult, divCheckedState]

/-- `FlatFee(fee)` credits `flatAfter`. -/
@[solcore_law] theorem flat_law (fee amount : Word) (h : Heap) :
    CallOutcome (invokeBody p (FlatAfter.body p) [] [flatValue fee, uintValue amount]) h
      (.ok (uintValue (flatAfter fee amount))) h.evm := by
  by_cases more : amount > fee
  · have sub : SubFits amount fee := Fin.le_of_lt more
    solcore_run FlatAfter [flatAfter, more, sub, StdLaws.checkedResult, checkedState, uint_constructed]
  · solcore_run FlatAfter [flatAfter, more, uint_constructed]

/-- `Stacked(BasisFee(bps), FlatFee(fee))` applies the basis fee first, then the flat fee. -/
@[solcore_law] theorem stacked_law (bps fee amount : Word) (h : Heap) (small : bps.val ≤ 10000)
    (fits : MulFits amount bps Word.maximum) :
    CallOutcome (invokeBody p (StackedAfter.body p) StackedAfter.evidence
      [stackedValue (basisValue bps) (flatValue fee), uintValue amount]) h
      (.ok (uintValue (flatAfter fee (basisAfter bps amount)))) h.evm := by
  solcore_run StackedAfter [small, fits]

/-- `settle` at `Direct` and the stacked policy (VaultPremium). -/
@[solcore_law] theorem settlePremium_law (bps fee amount : Word) (h : Heap) (small : bps.val ≤ 10000)
    (fits : MulFits amount bps Word.maximum) :
    CallOutcome (applyFunction p SettlePremium.instantiation SettlePremium.evidence
      [directValue, stackedValue (basisValue bps) (flatValue fee), uintValue amount]) h
      (.ok ((addressValue (Evm.caller h.evm)).product (uintValue (flatAfter fee (basisAfter bps amount)))))
      h.evm := by
  solcore_run SettlePremium [small, fits]

/-- `Signed`'s originator: the address `ecrecover` reads back. -/
@[solcore_law] theorem signedOriginator_returns (digest v r sig : Word) (h : Heap) {t : Evm.State} {c n : Nat}
    [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply digest v r sig h.evm).word ≠ Word.zero)
    (nonzero : ecrecoverSigner digest v r sig h.evm ≠ Word.zero) :
    CallOutcome (invokeBody p (SignedOriginator.body p) [] [signedValue digest v r sig]) h
      (.ok (addressValue (ecrecoverSigner digest v r sig h.evm))) (ecrecoverAfter digest v r sig h.evm) := by
  solcore_run SignedOriginator [room, bound, called, nonzero, ecrecoverResult, ecrecoverState]

/-- A zero word read back reverts with `ecrecover`'s `ECRecoverFailed()`. -/
@[solcore_law] theorem signedOriginator_zero (digest v r sig : Word) (h : Heap) {t : Evm.State} {c n : Nat}
    [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply digest v r sig h.evm).word ≠ Word.zero)
    (zero : ecrecoverSigner digest v r sig h.evm = Word.zero) :
    CallOutcome (invokeBody p (SignedOriginator.body p) [] [signedValue digest v r sig]) h
      (.error (.fault (.halted (.revert (errorBytes recoverFailed)))))
      (errorState recoverFailed (ecrecoverAfter digest v r sig h.evm)) := by
  solcore_run SignedOriginator [room, bound, called, zero, ecrecoverResult, ecrecoverState]

/-- A malleable `s` reverts with `MalleableSignatureRejected()` before the call. -/
@[solcore_law] theorem signedOriginator_malleable (digest v r sig : Word) (h : Heap)
    {t : Evm.State} {c n : Nat}
    [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) (malleable : ¬ sig ≤ malleableBound) :
    CallOutcome (invokeBody p (SignedOriginator.body p) [] [signedValue digest v r sig]) h
      (.error (.fault (.halted (.revert (errorBytes malleableSignature)))))
      (errorState malleableSignature h.evm) := by
  solcore_run SignedOriginator [room, malleable, ecrecoverResult, ecrecoverState]

/-- `settle` at `Signed` and `FlatFee` (VaultGasless), one law per outcome of the originator. -/
@[solcore_law] theorem settleSigned_returns (digest v r sig fee amount : Word) (h : Heap) {t : Evm.State}
    {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply digest v r sig h.evm).word ≠ Word.zero)
    (nonzero : ecrecoverSigner digest v r sig h.evm ≠ Word.zero) :
    CallOutcome (applyFunction p SettleSigned.instantiation SettleSigned.evidence
      [signedValue digest v r sig, flatValue fee, uintValue amount]) h
      (.ok ((addressValue (ecrecoverSigner digest v r sig h.evm)).product (uintValue (flatAfter fee amount))))
      (ecrecoverAfter digest v r sig h.evm) := by
  solcore_run SettleSigned [room, bound, called, nonzero]

@[solcore_law] theorem settleSigned_zero (digest v r sig fee amount : Word) (h : Heap) {t : Evm.State}
    {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n) (bound : sig ≤ malleableBound)
    (called : (ecrecoverReply digest v r sig h.evm).word ≠ Word.zero)
    (zero : ecrecoverSigner digest v r sig h.evm = Word.zero) :
    CallOutcome (applyFunction p SettleSigned.instantiation SettleSigned.evidence
      [signedValue digest v r sig, flatValue fee, uintValue amount]) h
      (.error (.fault (.halted (.revert (errorBytes recoverFailed)))))
      (errorState recoverFailed (ecrecoverAfter digest v r sig h.evm)) := by
  solcore_run SettleSigned [room, bound, called, zero]

@[solcore_law] theorem settleSigned_malleable (digest v r sig fee amount : Word) (h : Heap) {t : Evm.State}
    {c n : Nat} [Allocated h.evm t c] [FreeMemory t n] (room : c + 128 ≤ n)
    (malleable : ¬ sig ≤ malleableBound) :
    CallOutcome (applyFunction p SettleSigned.instantiation SettleSigned.evidence
      [signedValue digest v r sig, flatValue fee, uintValue amount]) h
      (.error (.fault (.halted (.revert (errorBytes malleableSignature)))))
      (errorState malleableSignature h.evm) := by
  solcore_run SettleSigned [room, malleable]
end

#print axioms basis_le
#print axioms flat_le
#print axioms directOriginator_law
#print axioms noFee_law
#print axioms settleDirect_law
#print axioms basis_law
#print axioms flat_law
#print axioms stacked_law
#print axioms settlePremium_law
#print axioms signedOriginator_returns
#print axioms signedOriginator_zero
#print axioms signedOriginator_malleable
#print axioms settleSigned_returns
#print axioms settleSigned_zero
#print axioms settleSigned_malleable

end Solcore.Prove.VaultsTest.Engine
