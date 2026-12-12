import StdProofs
import Sol.Main

/-! `tests/e2e/abi-method-fields`, the module `abi_method_fields` of `Sol.Main` (its contract `C`):
the methods that return their argument, any value of its type, `o`, which returns `One(())`
through the derived `Generic.from` and `Generic.to`, `envelope`, which returns `.Hit(One(()))`, and
`descriptors`, the five selector and signature words of the e2e test, through the `MethodFields<One>`
impl the writer generates from the compiler's derived clause. `a` is not loaded: its body uses the
derived `ABIAttribs` of `Row` and its decoder, and the loader leaves out a body with evidence of a
derived impl. -/
namespace Solcore.Prove.E2ETest.AbiMethodFields
open StdLaws SourceSemantics Dynamic Eval

solcore_prepare Sol.Main.abi_method_fields.C.contract["r"] as R
solcore_prepare Sol.Main.abi_method_fields.C.contract["g"] as G
solcore_prepare Sol.Main.abi_method_fields.C.contract["e"] as E
solcore_prepare Sol.Main.abi_method_fields.C.contract["f"] as F
solcore_prepare Sol.Main.abi_method_fields.C.contract["boxed"] as Boxed
solcore_prepare Sol.Main.abi_method_fields.C.contract["outer"] as Outer
solcore_prepare Sol.Main.abi_method_fields.C.contract["o"] as O
solcore_prepare Sol.Main.abi_method_fields.C.contract["envelope"] as Envelope
solcore_prepare Sol.Main.abi_method_fields.One.«impl#Generic».from.definition as OneFrom
solcore_prepare Sol.Main.abi_method_fields.One.«impl#Generic».to.definition as OneTo

/-- `One(())`. -/
noncomputable abbrev oneValue : Value :=
  .constructed ⟨⟨Sol.Main.abi_method_fields.One.id, 0⟩, [], [.constructor (.builtin .unit)],
    TypeSystem.Ty.nominal Sol.Main.abi_method_fields.One.id []⟩ [.unit]

/-- `Envelope.Hit(One(()))`. -/
noncomputable abbrev envelopeValue : Value :=
  .constructed ⟨⟨Sol.Main.abi_method_fields.Envelope.id, 0⟩, [],
    [TypeSystem.Ty.nominal Sol.Main.abi_method_fields.One.id []],
    TypeSystem.Ty.nominal Sol.Main.abi_method_fields.Envelope.id []⟩ [oneValue]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem r_returns (v : Value) (s : Evm.State) : Returns p (R.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run R

theorem g_returns (v : Value) (s : Evm.State) : Returns p (G.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run G

theorem e_returns (v : Value) (s : Evm.State) : Returns p (E.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run E

theorem f_returns (v : Value) (s : Evm.State) : Returns p (F.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run F

theorem boxed_returns (v : Value) (s : Evm.State) : Returns p (Boxed.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Boxed

theorem outer_returns (v : Value) (s : Evm.State) : Returns p (Outer.body p) [] [v] s v s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Outer

theorem o_returns (s : Evm.State) : Returns p (O.body p) [] [oneValue] s oneValue s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run O [OneFrom, OneTo]

theorem envelope_returns (s : Evm.State) : Returns p (Envelope.body p) [] [] s envelopeValue s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Envelope

end

section
open StdLaws.Entry
open Core (Word)
open Tactic (implEvidence evidenceDictionary)

local notation "nonPayable" => TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id []
local notation "OneTy" => TypeSystem.Ty.nominal Sol.Main.abi_method_fields.One.id []

/-! `descriptors`: the generated `MethodFields<One>` spells `One`'s field shape `TupleValue<()>` as
`()`, so `O`'s method selectors at `One` are of `o(())`. -/
solcore_fields_tuple FieldsUnit as FieldsTupleUnit
def FieldsOne.bytes : Evm.Bytes := FieldsTupleUnit.bytes
solcore_data FieldsOne.member : TraitEvidence :=
  implEvidence Sol.Main.abi_method_fields.One.«impl#MethodFields».signature [] [FieldsTupleUnit.member]
solcore_derive Sol.Main.abi_method_fields.One.«impl#MethodFields».methodFields.definition as FieldsOne
    in Sol.Main.program at [] with evidenceDictionary [FieldsTupleUnit.member]
  | (proxy : Value) => [proxy] yields (.ok (.string FieldsOne.bytes)) leaving id

solcore_sig_leaf Sol.Main.abi_method_fields.«impl#SigString<O>» as SigO in Sol.Main.program := "o"
solcore_selector SigO FieldsOne as DSelector in Sol.Main.program
  at [nonPayable, OneTy, .function OneTy OneTy]
solcore_selector SigO FieldsOne as MSelector in Sol.Main.program
  at [nonPayable, .unit, .function OneTy .unit]
solcore_selector SigO FieldsUint as USelector in Sol.Main.program
  at [nonPayable, .unit, .function uintTy .unit]

local notation "selectorSig" => Sol.Std.dispatch.«impl#Selector<Method($0,$1,$2,$3,$4)>».signature

solcore_sig_generic Sol.Main.abi_method_fields.One.«impl#Generic» at [] using SigUnit as SigOne
  in Sol.Main.program
solcore_sig_method SigO FieldsOne SigOne as SigD in Sol.Main.program
  at [nonPayable, .function OneTy OneTy]

solcore_data DSel.member : TraitEvidence := implEvidence selectorSig
  [(SigO.member).goal.subject, nonPayable, (FieldsOne.member).goal.subject, OneTy, .function OneTy OneTy]
  [SigO.member, FieldsOne.member]
solcore_data MSel.member : TraitEvidence := implEvidence selectorSig
  [(SigO.member).goal.subject, nonPayable, (FieldsOne.member).goal.subject, .unit, .function OneTy .unit]
  [SigO.member, FieldsOne.member]
solcore_data USel.member : TraitEvidence := implEvidence selectorSig
  [(SigO.member).goal.subject, nonPayable, uintTy, .unit, .function uintTy .unit]
  [SigO.member, FieldsUint.member]
solcore_prepare Sol.Main.abi_method_fields.selectorFor.definition as SelForD in Sol.Main.program
  at [(DSel.member).goal.subject] with evidenceDictionary [DSel.member]
solcore_prepare Sol.Main.abi_method_fields.selectorFor.definition as SelForM in Sol.Main.program
  at [(MSel.member).goal.subject] with evidenceDictionary [MSel.member]
solcore_prepare Sol.Main.abi_method_fields.selectorFor.definition as SelForU in Sol.Main.program
  at [(USel.member).goal.subject] with evidenceDictionary [USel.member]
solcore_prepare Sol.Main.abi_method_fields.methodSelector.definition as MethodSel in Sol.Main.program
  at [(SigO.member).goal.subject, OneTy] with evidenceDictionary [SigO.member, FieldsOne.member]
solcore_prepare Sol.Main.abi_method_fields.scalarSelector.definition as ScalarSel in Sol.Main.program
  at [(SigO.member).goal.subject] with evidenceDictionary [SigO.member]
solcore_prepare Sol.Main.abi_method_fields.C.contract["descriptors"] as Desc

theorem descriptors_spelled {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State) :
    Returns p (Desc.body p) [] [] s
      (.product (uintValue (methodSelector SigO.bytes FieldsOne.bytes))
        (.product (uintValue (Evm.hashBytes SigD.bytes))
          (.product (uintValue (methodSelector SigO.bytes FieldsOne.bytes))
            (.product (uintValue (methodSelector SigO.bytes FieldsUint.bytes))
              (uintValue (Evm.hashBytes SigOne.bytes)))))) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Desc [SelForD, SelForM, SelForU, MethodSel, ScalarSel, uint_constructed]

/-- `o(())`'s selector. -/
theorem descriptor_word : methodSelector SigO.bytes FieldsOne.bytes = Word.ofNatModulo 0x483d1c5f := by
  decide +kernel
/-- `o(uint256)`'s selector. -/
theorem scalar_word : methodSelector SigO.bytes FieldsUint.bytes = Word.ofNatModulo 0xae04cf7d := by
  decide +kernel
/-- `keccak256("o(())")`. -/
theorem sigD_hash : Evm.hashBytes SigD.bytes =
    Word.ofNatModulo 0x483d1c5fe6cc67142bdf6d5d55a289a29e782cd2411fe13b4d61157ace29adc6 := by
  decide +kernel
/-- `keccak256("")`: `One`'s own spelling is its representation's, the unit's, which is empty. -/
theorem sigOne_hash : Evm.hashBytes SigOne.bytes =
    Word.ofNatModulo 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by
  decide +kernel

/-- The e2e test's five words. -/
theorem descriptors_returns {p : Program} (ext : Sol.Main.program.Extends p) (s : Evm.State) :
    Returns p (Desc.body p) [] [] s
      (.product (uintValue (Word.ofNatModulo 0x483d1c5f))
        (.product (uintValue (Word.ofNatModulo
            0x483d1c5fe6cc67142bdf6d5d55a289a29e782cd2411fe13b4d61157ace29adc6))
          (.product (uintValue (Word.ofNatModulo 0x483d1c5f))
            (.product (uintValue (Word.ofNatModulo 0xae04cf7d))
              (uintValue (Word.ofNatModulo
                0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470)))))) s := by
  have spelled := descriptors_spelled ext s
  rwa [descriptor_word, sigD_hash, scalar_word, sigOne_hash] at spelled

end

section Entry
open StdLaws.Entry
open Core (Word wordModulus)

solcore_prepare_entry Sol.Main.abi_method_fields.C.contract as CEntry

local notation "main" => Sol.Main.program
local notation "AtRuntime" => EntryRevertsExact main (CEntry.Runtime.body main) [] []

/-- A selector no row matches, without payment, reverts with the default fallback's selector. -/
theorem fallback_zero (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (miss : Misses CEntry.rows s) (zero : Evm.callvalue s = Word.zero) :
    AtRuntime s [0x49, 0x24, 0xae, 0xf0] :=
  CEntry.certificate.revertsExact (.refl _) Sol.Main.faultCatalog (CEntry.default_zero (.refl _) s fits miss zero)

/-- Every method and the default fallback reject payment, for every calldata prefix. -/
theorem nonpayable (s : Evm.State) (fits : s.call.calldata.length < wordModulus)
    (paid : Evm.callvalue s ≠ Word.zero) : AtRuntime s [0xb5, 0x98, 0x8e, 0xa3] := by
  apply CEntry.certificate.allRevert (.refl _) Sol.Main.faultCatalog fits
    (CEntry.Fallback.rejects_value (.refl _) (enter s) paid)
  intro row member
  change row ∈ CEntry.rows at member
  simp only [CEntry.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CEntry.Methods.r.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.g.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.o.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.e.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.f.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.a.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.envelope.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.boxed.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.outer.rejects_value (.refl _) (enter s) paid
  · exact CEntry.Methods.descriptors.rejects_value (.refl _) (enter s) paid

end Entry

end Solcore.Prove.E2ETest.AbiMethodFields
