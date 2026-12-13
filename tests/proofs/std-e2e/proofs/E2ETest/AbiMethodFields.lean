import StdProofs
import Sol.Main

/-! `tests/e2e/abi-method-fields`, the module `abi_method_fields` of `Sol.Main` (its contract `C`):
the methods that return their argument, any value of its type, `o`, which returns `One(())`
through the derived `Generic.from` and `Generic.to`, `envelope`, which returns `.Hit(One(()))`, and
`descriptors`, the five selector and signature words of the e2e test, through the `MethodFields<One>`
impl the writer generates from the compiler's derived clause. For `a`, `lookup_row` reads element `i`
of a calldata `array<Row>` from its element's decode; `a` itself takes element `0`, whose literal
runs `uint256`'s `fromInteger` (`UintFromInteger.law`), as `a_returns` shows. -/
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
open Core (Word)
open Tactic (implEvidence evidenceDictionary)

local notation "rowTy" => TypeSystem.Ty.constructor
  (TypeSystem.TypeConstructorId.declaration Sol.Main.abi_method_fields.Row.id)
local notation "unitTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.unit)

/-! `a`'s calldata `array<Row>`. `Row(uint256, U)` with `U = ()` derives `ABIAttribs`
as std's pair `(uint256, ())` (`RowAttribs`, its `headSize` law `RowHead.law`) and `ABIDecode` as
`Generic.to` of std's pair decode (`UintUnitDecode`), so a `Row` decodes from one word. -/

solcore_abi_attribs_pair UintAttribs UnitAttribs as UintUnitAttribs
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(($0,$1),$4),($2,$3)>».decode.definition as UintUnitDecode
  at [uintTy, unitTy, uintTy, unitTy, calldataReaderTy]
  with evidenceDictionary [readerMember, UnitDecode.member, UintDecode.member, UintAttribs.member]

solcore_data RowAttribs.type : TypeSystem.Ty := rowTy
solcore_data RowAttribs.member : TraitEvidence :=
  implEvidence Sol.Main.abi_method_fields.Row.«impl#AbiAttribs».signature [] []
abbrev RowAttribs.width : Word := Word.ofNatModulo 32
solcore_prepare Sol.Main.abi_method_fields.Row.«impl#AbiAttribs».headSize.definition as RowHead

@[solcore_law] theorem RowHead.law {p : Program} (ext : Sol.Main.program.Extends p) (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (RowHead.body p) RowHead.evidence [proxy]) h (.ok (.word RowAttribs.width)) h.evm := by
  have sum : UintUnitAttribs.width = Word.ofNatModulo 32 := by decide
  solcore_run RowHead [sum]

solcore_data RowDecoder.member : TraitEvidence :=
  implEvidence Sol.Main.abi_method_fields.Row.«impl#AbiDecode».signature [calldataReaderTy] [readerMember]

solcore_abi_element RowAttribs as RowElement in Sol.Main.program
solcore_abi_calldata_array rowTy as RowCalldataArray in Sol.Main.program
solcore_calldata_array rowTy => rowTy attribs RowElement length RowCalldataArray decoder RowDecoder.member
  as RowCalldata in Sol.Main.program
solcore_abi_get_reader RowCalldata.elemType as RowElemReader in Sol.Main.program

solcore_prepare Sol.Main.abi_method_fields.Row.«impl#AbiDecode».decode.definition as RowDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_prepare Sol.Main.abi_method_fields.Row.«impl#Generic».to.definition as RowTo

/-- `Row(w, ())`. -/
noncomputable abbrev rowValue (w : Word) : Value :=
  .constructed ⟨⟨Sol.Main.abi_method_fields.Row.id, 0⟩, [], [uintTy, .unit],
    TypeSystem.Ty.nominal Sol.Main.abi_method_fields.Row.id []⟩ [uintValue w, .unit]

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- std's pair decode at `(uint256, ())`: the word, and the unit, which reads nothing. -/
theorem uintUnit_decode (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (UintUnitDecode.body p) UintUnitDecode.evidence
      [decoderValue (.product uintTy unitTy) ptr, .word off]) h
      (.ok (.product (uintValue (wordAt h.evm (ptr.val + off.val))) .unit)) h.evm := by
  have stdExt : Sol.Std.program.Extends p := by solcore_extension
  have left (cells : List Cell) := UintDecode.law stdExt ptr off ⟨cells, h.evm⟩ bound
  solcore_run UintUnitDecode [decoder_constructed]

/-- A `Row` decodes from its one word. -/
theorem row_decode (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (RowDecode.body p) RowDecode.evidence [decoderValue rowTy ptr, .word off]) h
      (.ok (rowValue (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  have pair (cells : List Cell) := uintUnit_decode ext ptr off ⟨cells, h.evm⟩ bound
  solcore_run RowDecode [RowTo, decoder_constructed]

/-- An element's decode is `Row`'s decode at the element's reader. -/
theorem elem_decode (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
    (decode : ∀ cells : List Cell, CallOutcome (invokeBody p (RowDecode.body p) RowDecode.evidence
      [decoderValue rowTy ptr, .word off]) ⟨cells, h.evm⟩ (.ok v) σ) :
    CallOutcome (invokeBody p (RowCalldata.Elem.body p) RowCalldata.Elem.evidence
      [decoderValue RowCalldata.elemType ptr, .word off]) h (.ok v) σ := by
  solcore_run RowCalldata.Elem [decoder_constructed]

/-- `x[i]` is the `Row` of element `i`'s word. -/
theorem lookup_row (ptr i : Word) (h : Heap)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize h.evm).val) (inside : i < Evm.calldataload ptr h.evm)
    (fits : HeadFits (Evm.calldataload ptr h.evm) RowElement.width)
    (elemsIn : (ptr.add (Word.ofNatModulo 32)).val + ((Evm.calldataload ptr h.evm).mul RowElement.width).val
      ≤ (Evm.calldatasize h.evm).val)
    (bound : (ptr.add (Word.ofNatModulo 32)).val + (i.mul RowElement.width).val + 32 ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (RowCalldata.Lookup.body p) RowCalldata.Lookup.evidence
      [.product (calldataArray rowTy ptr) (uintValue i)]) h
      (.ok (rowValue (wordAt h.evm ((ptr.add (Word.ofNatModulo 32)).val + (i.mul RowElement.width).val)))) h.evm :=
  RowCalldata.Lookup.law ext ptr i h _ h.evm lenIn inside fits elemsIn fun cells =>
    elem_decode ext _ _ _ ⟨cells, h.evm⟩ _ fun cells =>
      row_decode ext (ptr.add (Word.ofNatModulo 32)) (i.mul RowElement.width) ⟨cells, h.evm⟩ bound

end

solcore_prepare Sol.Main.abi_method_fields.C.contract["a"] as A

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `a` returns element `0` of its calldata `array<Row>`: its literal `0` runs `uint256`'s
`fromInteger` (`UintFromInteger.law`), and the read is `lookup_row` at `0`. -/
theorem a_returns (ptr : Word) (s : Evm.State)
    (lenIn : ptr.val + 32 ≤ (Evm.calldatasize s).val) (inside : Word.zero < Evm.calldataload ptr s)
    (fits : HeadFits (Evm.calldataload ptr s) RowElement.width)
    (elemsIn : (ptr.add (Word.ofNatModulo 32)).val + ((Evm.calldataload ptr s).mul RowElement.width).val
      ≤ (Evm.calldatasize s).val)
    (bound : (ptr.add (Word.ofNatModulo 32)).val + 32 ≤ (Evm.calldatasize s).val) :
    Returns p (A.body p) [] [calldataArray rowTy ptr] s
      (rowValue (wordAt s (ptr.add (Word.ofNatModulo 32)).val)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  have zero : Word.zero.mul RowElement.width = Word.zero := by decide
  have look (cells : List Cell) :=
    lookup_row ext ptr Word.zero ⟨cells, h.evm⟩ lenIn inside fits elemsIn (by rw [zero]; exact bound)
  have at0 : (ptr.add (Word.ofNatModulo 32)).val + Word.zero.val = (ptr.add (Word.ofNatModulo 32)).val := rfl
  simp only [zero, at0] at look
  have ofZero : Word.ofIntModulo 0 = Word.zero := by decide
  solcore_run A [ofZero]

end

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
