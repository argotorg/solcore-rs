import StdProofs.ABI.Heads
import StdProofs.UnitDispatch
import Solcore.Prove.Project.Entry.Prepare

/-! One-word ABI values encoded into memory: each one-word type's `encodeInto`, and `abi_encode` of
`bool`, `uint256` and `address` (on success it writes the word, then the length, then the new free
pointer).

`solcore_abi_word_encoder L for impl at (x : T) giving v storing w named law, invalid` prepares
`impl`'s `encodeInto` as `L`, with its evidence `L.member`, and states two laws: `law`, that it writes
`w` at `base + off` and returns the tail, and `invalid`, that it halts when that word does not fit
in memory. `via r` says the body reads `v` as `r`, and `computing c` that it computes `w` as `c`
(each the same value, `c` by the run's `facts`). With `encoding E at ty with A [as y] named all, fits`,
it also prepares `abi_encode` at `ty` as `E` (`A` is the type's `ABIAttribs` node) and states `all`,
`wordAllocation`'s result and state in every case, and `fits`, the buffer at the free pointer when
64 bytes fit; `as y` names the value `y` in those two. `ABI/Words` uses it for `bytes32` and
`bytes4`. `solcore_abi_word_encoding E at ty with A by L law, invalid at (x : T) giving v storing w
named all, fits` states the same of an `encodeInto` prepared elsewhere as `L`, with its laws `law`
and `invalid`. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary storageRef)
open Solcore.Prove.Project.Entry (field)
local notation "w32" => Word.ofNatModulo 32
local notation "memBytes" => storageRef Sol.Std.std.memory.id (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id))

solcore_data UnitEncodeInto.member : TraitEvidence := implEvidence Sol.Std.std.«impl#ABIEncode<()>».signature [] []

/-- The byte contents are three ordered writes. The payload precedes the length and the new free pointer. -/
def wordBufferAt (ptr : Word) (s : Evm.State) (v : Word) : Evm.State :=
  let payload := ptr.add w32
  storeAt (storeAt (storeAt (grow s 96) (ptr.val + 32) v) ptr.val w32) 64 (payload.add w32)

/-- Writing the payload, length and free pointer leaves storage unchanged. -/
theorem storage_wordBufferAt (ptr : Word) (s : Evm.State) (v : Word) :
    (wordBufferAt ptr s v).storage = s.storage :=
  (storage_storeAt _ _ _).trans ((storage_storeAt _ _ _).trans
    ((storage_storeAt _ _ _).trans (storage_after_grow s 96)))

def wordEncoded (s : Evm.State) (v : Word) := wordBufferAt (freePtr s) s v

/-- Encoding a one-word result at the free pointer leaves storage unchanged. -/
theorem storage_wordEncoded (s : Evm.State) (v : Word) : (wordEncoded s v).storage = s.storage :=
  storage_wordBufferAt (freePtr s) s v

private theorem payload_val {ptr : Word} (fits : ptr.val + 64 ≤ wordModulus) :
    (ptr.add w32).val = ptr.val + 32 := by
  change (ptr.val + 32) % wordModulus = _
  exact Nat.mod_eq_of_lt (by omega)

theorem payload_length (a : Word) : (a.add w32).sub a = w32 := by
  apply Fin.ext
  change ((wordModulus - a.val) + ((a.val + 32) % wordModulus)) % wordModulus = 32
  rw [Nat.add_mod_mod, show wordModulus - a.val + (a.val + 32) = wordModulus + 32 by have := a.isLt; omega]
  rfl

/-- The allocation can fail at either MSTORE. The second failure keeps the payload write. -/
def wordAllocationAt (ptr : Word) (s : Evm.State) (v : Word) : Option Word × Evm.State :=
  let dataPtr := ptr.add w32
  let initial := grow s 96
  if dataPtr.val + 32 ≤ wordModulus then
    let payload := storeAt initial dataPtr.val v
    if ptr.val + 32 ≤ wordModulus then
      (some ptr, storeAt (storeAt payload ptr.val w32) 64 (dataPtr.add w32))
    else (none, payload)
  else (none, initial)

def wordAllocation (s : Evm.State) (v : Word) := wordAllocationAt (freePtr s) s v

solcore_data bufferResult : Option Word → Except Stop Value := fun
  | none => .error (.fault (.halted .invalid))
  | some ptr => .ok (memBytes ptr)

theorem wordAllocation_fits (s : Evm.State) (v : Word) (fits : (freePtr s).val + 64 ≤ wordModulus) :
    wordAllocation s v = (some (freePtr s), wordEncoded s v) := by
  simp [wordAllocation, wordAllocationAt, wordEncoded, wordBufferAt, payload_val fits, show (freePtr s).val + 32 ≤ wordModulus by omega,
    show (freePtr s).val + 32 + 32 ≤ wordModulus by omega]

structure AllocationCases (call : EvalM Value) (h : Heap) (ptr v : Word) : Prop where
  success : ∀ (_ : (ptr.add w32).val + 32 ≤ wordModulus) (_ : ptr.val + 32 ≤ wordModulus),
    CallOutcome call h (.ok (memBytes ptr))
      (storeAt (storeAt (storeAt (grow h.evm 96) (ptr.add w32).val v) ptr.val w32)
        64 ((ptr.add w32).add w32))
  badHeader : ∀ (_ : (ptr.add w32).val + 32 ≤ wordModulus) (_ : ¬ ptr.val + 32 ≤ wordModulus),
    CallOutcome call h (.error (.fault (.halted .invalid))) (storeAt (grow h.evm 96) (ptr.add w32).val v)
  badPayload : ∀ (_ : ¬ (ptr.add w32).val + 32 ≤ wordModulus),
    CallOutcome call h (.error (.fault (.halted .invalid))) (grow h.evm 96)

theorem AllocationCases.outcome {call h ptr v} (cases : AllocationCases call h ptr v) :
    let a := wordAllocationAt ptr h.evm v
    CallOutcome call h (bufferResult a.1) a.2 := by
  by_cases dataFits : (ptr.add w32).val + 32 ≤ wordModulus
  · by_cases headerFits : ptr.val + 32 ≤ wordModulus
    · simpa only [wordAllocationAt, ite_eq_left dataFits, ite_eq_left headerFits, bufferResult] using cases.success dataFits headerFits
    · simpa only [wordAllocationAt, ite_eq_left dataFits, ite_eq_right headerFits, bufferResult] using cases.badHeader dataFits headerFits
  · simpa only [wordAllocationAt, ite_eq_right dataFits, bufferResult] using cases.badPayload dataFits

/-- `abi_encode` at the one-word type `ty` as `enc`, over its `ABIAttribs` node `attribs` and its
`encodeInto` prepared as `label` with the laws `law` and `invalid`, at the value `v` of `x : t`
that stores `w`: the laws `all` and `fits`. -/
def wordEncoding (enc : Ident) (ty : Term) (attribs label law invalid x : Ident) (t v w : Term)
    (all fits : Ident) : CommandElabM Unit := do
  let plain := plainBinders [`p, `ext, `base, `off, `tail, `h, `fits, `bad]
  -- The notations `w32` and `memBytes` as terms: the function runs in other modules too.
  let width ← `(Word.ofNatModulo 32)
  let buffer ← `(storageRef Sol.Std.std.memory.id
    (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)))
  elabCommand (← `(solcore_prepare Sol.Std.std.abi_encode.definition as $enc at [$ty]
    with evidenceDictionary [$(field attribs `member), $(field label `member)]))
  let call ← `(applyFunction p $(field enc `instantiation) $(field enc `evidence) [$v])
  -- The three cases of the allocation: both words fit, the header does not, the payload does not.
  elabCommand <| plain (← `(private theorem $(field enc `allocationCases) {p : Program} (ext : Sol.Std.program.Extends p)
      ($x : $t) (h : Heap) : AllocationCases $call h (freePtr h.evm) $w := by
    constructor
    · intro df hf
      have payload (h' : Heap) := $law ext $x ((freePtr h.evm).add $width) Word.zero
        (.word (((freePtr h.evm).add $width).add $width)) h' (by simpa only [Word.add_zero] using df)
      have store (h' : Heap) (v : Word) := mstore_law ext (freePtr h.evm) v h' hf
      solcore_run $enc:ident [storageRef, Word.add_zero, payload_length]
    · intro df hf
      have payload (h' : Heap) := $law ext $x ((freePtr h.evm).add $width) Word.zero
        (.word (((freePtr h.evm).add $width).add $width)) h' (by simpa only [Word.add_zero] using df)
      have store (h' : Heap) := mstore_invalid ext (freePtr h.evm) $width h' hf
      solcore_run $enc:ident [Word.add_zero, payload_length]
    · intro df
      have payload (h' : Heap) := $invalid ext $x ((freePtr h.evm).add $width) Word.zero
        (.word (((freePtr h.evm).add $width).add $width)) h' (by simpa only [Word.add_zero] using df)
      solcore_run $enc:ident [Word.add_zero]))
  elabCommand <| plain (← `(@[solcore_law] theorem $all {p : Program} (ext : Sol.Std.program.Extends p)
      ($x : $t) (h : Heap) :
      CallOutcome $call h (bufferResult (wordAllocation h.evm $w).1) (wordAllocation h.evm $w).2 :=
    ($(field enc `allocationCases) ext $x h).outcome))
  elabCommand <| plain (← `(@[solcore_law] theorem $fits {p : Program} (ext : Sol.Std.program.Extends p)
      ($x : $t) (h : Heap) (fits : (freePtr h.evm).val + 64 ≤ wordModulus) :
      CallOutcome $call h (.ok ($buffer (freePtr h.evm))) (wordEncoded h.evm $w) := by
    have run := $all ext $x h
    rw [wordAllocation_fits h.evm $w fits] at run
    exact run))

syntax "solcore_abi_word_encoder " ident " for " ident " at " "(" ident " : " term ")" &" giving " term:max
  (&" via " term:max)? &" storing " term:max (&" computing " term:max)?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")?
  &" named " ident ", " ident
  (&" encoding " ident " at " term:max " with " ident (" as " ident)? &" named " ident ", " ident)? : command

elab_rules : command
  | `(solcore_abi_word_encoder $label:ident for $impl:ident at ($x:ident : $t) giving $v $[via $r]? storing $w
      $[computing $c]? $[using [$facts,*]]? named $law:ident, $invalid:ident
      $[encoding $enc:ident at $ty with $attribs:ident $[as $y]? named $all:ident, $fits:ident]?) => do
    let plain := plainBinders [`p, `ext, `base, `off, `tail, `h, `fits, `bad]
    let facts := facts.getD ⟨#[]⟩
    let written := c.getD w
    let reads ← match r with
      | some r => `(tactic| rw [show $v = $r from rfl])
      | none => `(tactic| skip)
    elabCommand (← `(solcore_prepare $(field impl `encodeInto.definition) as $label))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := implEvidence $(field impl `signature) [] []))
    elabCommand <| plain (← `(@[solcore_law] theorem $law {p : Program} (ext : Sol.Std.program.Extends p)
        ($x : $t) (base off : Word) (tail : Value) (h : Heap) (fits : (base.add off).val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(field label `body) p) [] [$v, .word base, .word off, tail]) h
          (.ok tail) (storeAt h.evm (base.add off).val $w) := by
      have store (h : Heap) := mstore_law ext (base.add off) $written h fits
      $reads:tactic
      solcore_run $label:ident [$facts,*]))
    elabCommand <| plain (← `(@[solcore_law] theorem $invalid {p : Program} (ext : Sol.Std.program.Extends p)
        ($x : $t) (base off : Word) (tail : Value) (h : Heap) (bad : ¬ (base.add off).val + 32 ≤ wordModulus) :
        CallOutcome (invokeBody p ($(field label `body) p) [] [$v, .word base, .word off, tail]) h
          (.error (.fault (.halted .invalid))) h.evm := by
      have store (h : Heap) := mstore_invalid ext (base.add off) $written h bad
      $reads:tactic
      solcore_run $label:ident [$facts,*]))
    let some enc := enc | return
    let (some ty, some attribs, some all, some fits) := (ty, attribs, all, fits) | return
    -- `abi_encode`'s laws name the value `y` when given.
    let (x, v, w) := match y.join with
      | some y =>
        let rename : Syntax → Syntax := Syntax.rewriteBottomUp fun s =>
          if s.isIdent && s.getId == x.getId then mkIdentFrom s y.getId else s
        (y, (⟨rename v⟩ : Term), (⟨rename w⟩ : Term))
      | none => (x, v, w)
    wordEncoding enc ty attribs label law invalid x t v w all fits

/-- `abi_encode` at `ty` over an `encodeInto` prepared elsewhere as `L`, with its laws. -/
syntax "solcore_abi_word_encoding " ident " at " term:max " with " ident " by " ident ident ", " ident
  " at " "(" ident " : " term ")" &" giving " term:max &" storing " term:max &" named " ident ", " ident : command

elab_rules : command
  | `(solcore_abi_word_encoding $enc:ident at $ty with $attribs:ident by $label:ident $law:ident, $invalid:ident
      at ($x:ident : $t) giving $v storing $w named $all:ident, $fits:ident) =>
    wordEncoding enc ty attribs label law invalid x t v w all fits

solcore_abi_word_encoder BoolInto for Sol.Std.std.«impl#ABIEncode<bool>» at (b : Bool) giving (.bool b)
  storing (flagWord b) named boolEncodeInto_law, boolEncodeInto_invalid
  encoding EncodeBool at .bool with BoolAttribs named abiEncodeBool_all, abiEncodeBool_law
solcore_abi_word_encoder UintInto for Sol.Std.std.«impl#ABIEncode<uint256>» at (w : Word) giving (uintValue w)
  storing w named uintEncodeInto_law, uintEncodeInto_invalid
  encoding EncodeUint at uintTy with UintAttribs as v named abiEncodeUint_all, abiEncodeUint_law
solcore_abi_word_encoder AddressInto for Sol.Std.std.«impl#ABIEncode<address>» at (w : Word) giving (addressValue w)
  storing w named addressEncodeInto_law, addressEncodeInto_invalid
  encoding EncodeAddress at addressTy with AddressAttribs as v named abiEncodeAddress_all, abiEncodeAddress_law

end Solcore.Prove.StdLaws
