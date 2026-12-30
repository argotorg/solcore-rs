import StdProofs.ABI.Reader
import StdProofs.ABI.Heads
import StdProofs.Arithmetic
import StdProofs.Conversion
import StdProofs.Signatures
import StdProofs.Base.Words

/-! One-word ABI values decoded from calldata, and flat argument lists.

`solcore_abi_word_decode L at ty reading R giving v` states `L.law`: the `decode` of a one-word
type `ty`, prepared as `L` at the calldata reader with its reader `R` (`solcore_abi_reader`), returns
`v` of the word at `ptr + off`; with `checking C reverting d` before `giving`, a word that fails
`C` reverts with the selector `d`. It gives `uint256`'s law here, and `bytes32`'s, `bytes4`'s,
`bool`'s (`ABI/Words`), `word`'s and `byte`'s (`ABI/Decoding`). `address`'s is by hand: it reverts
through `decodedResult`, the form `FlatArgs` composes.

`AddressClean w` (`Conversion`'s: std's own test, the shift by 160) is the predicate the decoder and
entry laws state; `addressClean_iff` gives it as `w < 2^160`.

`FlatArgs` reads a static argument list: the read position is a byte offset into the original
calldata. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

inductive FlatArgs where
  | unit | uint | address | pair (left right : FlatArgs)

def FlatArgs.width : FlatArgs → Nat
  | .unit => 0
  | .uint | .address => 32
  | .pair a b => a.width + b.width

def wordAt (s : Evm.State) (i : Nat) : Word := Evm.calldataload (Word.ofNatModulo i) s

private def readFlat (uint addr : Word → Value) : FlatArgs → Evm.State → Nat → Option Value
  | .unit, _, _ => some .unit
  | .uint, s, i => some (uint (wordAt s i))
  | .address, s, i => if (wordAt s i).val < 2^160 then some (addr (wordAt s i)) else none
  | .pair a b, s, i => do return .product (← readFlat uint addr a s i) (← readFlat uint addr b s (i + a.width))

/- A full static head can fail only at a dirty address in these argument types. -/
solcore_data FlatArgs.read : FlatArgs → Evm.State → Nat → Option Value := readFlat uintValue addressValue

theorem FlatArgs.read_address (s : Evm.State) (i : Nat) :
    FlatArgs.address.read s i =
      if (wordAt s i).val < 2^160 then some (addressValue (wordAt s i)) else none := rfl

theorem FlatArgs.read_uint (s : Evm.State) (i : Nat) :
    FlatArgs.uint.read s i = some (uintValue (wordAt s i)) := rfl

def decodedResult : Option Value → Except Stop Value
  | some v => .ok v
  | none => selectorFault dirtyAddressSelector

def decodedState (r : Option Value) (s : Evm.State) : Evm.State :=
  if r.isSome then s else selectorState dirtyAddressSelector s

/-! Every decode node `L` states its outcome in one form: `L.read s ptr off`, the value or the
revert and the state after decoding at the reader `ptr` and the head offset `off` from `s`, and
`L.reads`: under `L.fits s ptr off`, the node's `decode` gives `L.read`. A static node (`FlatArgs`)
reads its shape at `ptr + off` (`staticRead`) and fits when its head lies in calldata
(`staticFits`); a dynamic node can change the state (a bytes-like value is copied to memory). -/

/-- A decode node's outcome: the value or the revert, and the state after. -/
abbrev Decoded := Except Stop Value × Evm.State

/-- A decode node's outcome at a state, a reader and a head offset. -/
abbrev DecodeRead := Evm.State → Word → Word → Decoded

/-- A static node's outcome: its shape's read at `ptr + off`, or a dirty address's revert. -/
noncomputable def staticRead (shape : FlatArgs) : DecodeRead := fun s ptr off =>
  (decodedResult (shape.read s (ptr.val + off.val)), decodedState (shape.read s (ptr.val + off.val)) s)

/-- A static node's head lies in calldata. -/
def staticFits (shape : FlatArgs) (s : Evm.State) (ptr off : Word) : Prop :=
  ptr.val + off.val + shape.width ≤ (Evm.calldatasize s).val

/-- A static node that decodes leaves the state alone. -/
theorem staticRead_ok {shape : FlatArgs} {s : Evm.State} {ptr off : Word} {x : Value} {t : Evm.State}
    (ok : staticRead shape s ptr off = (.ok x, t)) : t = s := by
  unfold staticRead at ok
  cases r : shape.read s (ptr.val + off.val) <;>
    simp only [r, decodedResult, decodedState, Option.isSome, Prod.mk.injEq, reduceCtorEq, false_and] at ok
  simp only [ite_true] at ok
  exact ok.2.symm

solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».decode.definition as UintDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>».decode.definition as AddressDecode
  at [calldataReaderTy] with evidenceDictionary [readerMember]
solcore_data UintDecode.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(uint256,$0),uint256>».signature [calldataReaderTy] [readerMember]
solcore_data AddressDecode.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder(address,$0),address>».signature [calldataReaderTy] [readerMember]
solcore_data UnitDecode.member : TraitEvidence :=
  implEvidence Sol.Std.std.«impl#ABIDecode<ABIDecoder((),$0),()>».signature [calldataReaderTy] [readerMember]

abbrev UintDecode.shape := FlatArgs.uint
abbrev AddressDecode.shape := FlatArgs.address
abbrev UnitDecode.shape := FlatArgs.unit

/-- `L.law`: the one-word `decode` prepared as `L` at the calldata reader, through its reader `R`.
Unchecked, it returns `v` of the word at `ptr + off`. With `checking C reverting d`, a word that
fails `C` reverts with the selector `d`, and `v` may be written `fun raw => …`. `facts`
are what the run needs to see through the type's constructor. -/
syntax "solcore_abi_word_decode " ident " at " term:max &" reading " ident
  (&" checking " ident &" reverting " ident)? &" giving " term (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? :
  command

elab_rules : command
  | `(solcore_abi_word_decode $label:ident at $ty reading $reader:ident $[checking $c reverting $d]?
      giving $v $[using [$facts,*]]?) => do
    let sub (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)
    let plain := plainBinders [`p, `ext, `ptr, `off, `h, `bound]
    let facts := facts.getD ⟨#[]⟩
    let word ← `(wordAt h.evm (ptr.val + off.val))
    let reads ← `(tactic| (
      obtain ⟨a, b⟩ := wordRead_fits bound
      have step (cells : List Cell) := $(sub reader `advance) ext ptr off ⟨cells, h.evm⟩ a
      have get (cells : List Cell) := $(sub reader `read) ext (ptr.add off) ⟨cells, h.evm⟩ b))
    let outcome (result state : Term) : CommandElabM Term :=
      `(CallOutcome (invokeBody p ($(sub label `body) p) $(sub label `evidence) [decoderValue $ty ptr, .word off]) h
        $result $state)
    match c, d with
    | some c, some d =>
      let (raw, value) ← match v with
        | `(fun $x:ident => $b) => pure (x, b)
        | _ => do let x := mkIdent `raw; pure (x, ← `($v $x))
      let stmt ← outcome (← `(guardedResult (decide ($c $raw)) $value $d)) (← `(guardedState (decide ($c $raw)) $d h.evm))
      elabCommand <| plain (← `(@[solcore_law] theorem $(sub label `law) {p : Program} (ext : Sol.Std.program.Extends p)
          (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
          let $raw := $word
          $stmt := by
        dsimp only
        $reads:tactic
        have atWord : wordAt h.evm (ptr.val + off.val) = Evm.calldataload (ptr.add off) h.evm := rfl
        by_cases clean : $c (Evm.calldataload (ptr.add off) h.evm) <;>
          solcore_run $label:ident [atWord, clean, guardedResult, guardedState, $d:ident, $facts,*]))
    | _, _ =>
      let stmt ← outcome (← `(.ok ($v $word))) (← `(h.evm))
      elabCommand <| plain (← `(@[solcore_law] theorem $(sub label `law) {p : Program} (ext : Sol.Std.program.Extends p)
          (ptr off : Word) (h : Heap) (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
          $stmt := by
        $reads:tactic
        solcore_run $label:ident [wordAt, $facts,*]))

solcore_abi_word_decode UintDecode at uintTy reading UintReader giving uintValue

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem AddressDecode.law (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val) :
    let val := FlatArgs.address.read h.evm (ptr.val + off.val)
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (decodedResult val) (decodedState val h.evm) := by
  dsimp only
  obtain ⟨a,b⟩ := wordRead_fits bound
  have step (cells : List Cell) := AddressReader.advance ext ptr off ⟨cells,h.evm⟩ a
  have get (cells : List Cell) := AddressReader.read ext (ptr.add off) ⟨cells,h.evm⟩ b
  let raw := Evm.calldataload (ptr.add off) h.evm
  have atWord : wordAt h.evm (ptr.val + off.val) = raw := rfl
  have atLoad : Evm.calldataload (ptr.add off) h.evm = raw := rfl
  by_cases ok : raw.val < 2^160
  · have clean := (addressClean_iff raw).mpr ok
    solcore_run AddressDecode [FlatArgs.read_address, atWord, atLoad, clean, ok, decodedResult, decodedState,
      guardedResult, guardedState, AddressClean]
  · have dirty : raw.shiftRight (Word.ofNatModulo 160) ≠ Word.zero := fun h => ok ((addressClean_iff raw).mp h)
    solcore_run AddressDecode [FlatArgs.read_address, atWord, atLoad, dirty, ok, decodedResult, decodedState,
      guardedResult, guardedState, AddressClean, dirtyAddressSelector_bytes, selectorState, dirtyAddress]

@[solcore_law] theorem AddressDecode.clean (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (clean : AddressClean (wordAt h.evm (ptr.val + off.val))) :
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (.ok (addressValue (wordAt h.evm (ptr.val + off.val)))) h.evm := by
  simp only [addressClean_iff] at clean
  simpa only [FlatArgs.read_address, ite_eq_left clean, decodedResult, decodedState, Option.isSome, ite_true]
    using AddressDecode.law ext ptr off h bound

@[solcore_law] theorem AddressDecode.dirty (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val + 32 ≤ (Evm.calldatasize h.evm).val)
    (dirty : ¬ AddressClean (wordAt h.evm (ptr.val + off.val))) :
    CallOutcome (invokeBody p (AddressDecode.body p) AddressDecode.evidence [decoderValue addressTy ptr, .word off]) h
      (selectorFault dirtyAddressSelector) (selectorState dirtyAddressSelector h.evm) := by
  simp only [addressClean_iff] at dirty
  simpa only [FlatArgs.read_address, ite_eq_right dirty, decodedResult, decodedState, Option.isSome, Bool.false_eq_true, ite_false]
    using AddressDecode.law ext ptr off h bound


end

end Solcore.Prove.StdLaws

