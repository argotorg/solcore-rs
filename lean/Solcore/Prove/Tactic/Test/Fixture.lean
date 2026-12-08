import Solcore.Prove.Project.Load
import Solcore.Prove.Tactic
import Solcore.Prove.Tactic.Callback

/-! The tactic tests' own library, independent of the std that solcore-lean ships.

`fixtures/base/std.sol` is a small std (library `std`, the only place the compiler admits its
five string intrinsics) and `fixtures/main.sol` a library on it. Each item exists because a
test in this directory needs its path. To regenerate, run the pinned compiler (`SOLCORE=` in
`scripts/check-*.sh`) in `fixtures/`: `solcore --std-root base --emit-sail -o OUT main.sol`;
copy `OUT/std.sail.json` to `base.sail.json`, `OUT/main.sail.json` to `main.sail.json`, and
update both hashes below. -/

solcore_load Sol.TestStd from "fixtures/base.sail.json"
  hash "d223d2e7205d94e1becc7a116cf2795a8724620526b0c90efc3710cc105fe6c0"
solcore_certify Sol.TestStd

solcore_load_project Sol.TestMain from "fixtures/main.sail.json"
  hash "0f1eaf6ccd07472f1f3c2881d5e5cd38cfbd3cd741a98198e75c1739add3d058"

namespace Solcore.Prove.Tactic.Test.Fixture
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

def discharge (sig : ProgramImplementationSignature) (types : List TypeSystem.Ty)
    (children : List TraitEvidence) : TraitEvidence :=
  .implementation (sig.head.applyParameters (sig.parameters.zip types)) (.declaration sig.id) children

def evidenceDictionary (entries : List TraitEvidence) : EvidenceEnvironment :=
  entries.map fun e => (e.goal, e)

/-- The one-word constructor of a nullary nominal type. -/
def wrapped (id : Resolved.DeclarationId) (w : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [], [.word], TypeSystem.Ty.nominal id []⟩ [.word w]

set_option quotPrecheck false
scoped notation "slotValue" => wrapped Sol.TestStd.std.slot.id
scoped notation "slotTy" => TypeSystem.Ty.nominal Sol.TestStd.std.slot.id []
local notation "sameWord" => discharge Sol.TestStd.std.«impl#Same<word>».signature [] []
local notation "putSlot" => discharge Sol.TestStd.std.«impl#Put<slot>».signature [] []
local notation "localId" => Resolved.LocalId.mk Sol.TestStd.std.clear.id
local notation "statement" => fun i : Nat => (⟨⟨Sol.TestStd.std.clear.id, i⟩⟩ : StatementId)

solcore_prepare Sol.TestStd.std.eqWord.definition as EqWord
solcore_prepare Sol.TestStd.std.ltWord.definition as LtWord
solcore_prepare Sol.TestStd.std.addWord.definition as AddWord
solcore_prepare Sol.TestStd.std.sload_.definition as Sload
solcore_prepare Sol.TestStd.std.sstore_.definition as Sstore
solcore_prepare Sol.TestStd.std.fail.definition as Fail
solcore_prepare Sol.TestStd.std.flip.definition as Flip
solcore_prepare Sol.TestStd.std.nonzero.definition as Nonzero
solcore_prepare Sol.TestStd.std.both.definition as Both
solcore_prepare Sol.TestStd.std.«impl#Same<word>».same.definition as SameWord
solcore_prepare Sol.TestStd.std.«impl#Same<box($0)>».same.definition as SameBox
  at [.word] with evidenceDictionary [sameWord]
solcore_prepare Sol.TestStd.std.differ.definition as Differ at [.word] with evidenceDictionary [sameWord]
solcore_prepare Sol.TestStd.std.«impl#Put<slot>».put.definition as PutSlot
solcore_prepare Sol.TestStd.std.putAt.definition as PutAt at [slotTy] with evidenceDictionary [putSlot]
solcore_prepare Sol.TestStd.std.clear.definition as Clear
solcore_prepare Sol.TestStd.std.check.definition as Check
solcore_prepare Sol.TestStd.std.checked.definition as Checked
solcore_prepare Sol.TestStd.std.«impl#Int<int8>».fromInteger.definition as Int8FromInteger
solcore_prepare Sol.TestStd.std.relay.definition as Relay at [.function .word .word]
  with evidenceDictionary [discharge Sol.Prelude.invokable1.signature [.word, .word] []]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as Invoke in Sol.TestStd.program at [.word, .unit]
solcore_prepare Sol.Prelude.invokable1.invoke.definition as InvokeWord in Sol.TestStd.program at [.word, .word]
solcore_prepare Sol.TestStd.std.concatLit.definition as ConcatLit
solcore_prepare Sol.TestStd.std.strlenLit.definition as StrlenLit
solcore_prepare Sol.TestStd.std.keccakLit.definition as KeccakLit
solcore_prepare Sol.TestStd.std.keccakWordLit.definition as KeccakWordLit
solcore_prepare Sol.TestStd.std.revertLit.definition as RevertLit
solcore_prepare Sol.Prelude.invokable1.invoke.definition as InvokeKeccakLit in Sol.TestStd.program at [.string, .word]

/-- The message written at offset zero before `fail` reverts with those 32 bytes. -/
def messageState (msg : Word) (s : Evm.State) : Evm.State :=
  { s with memory := Evm.writeWord s.memory 0 msg, memorySize := max s.memorySize 32 }

theorem storeMessage (msg : Word) (s : Evm.State) :
    Evm.mstore Word.zero msg s = .next none (messageState msg s) := rfl

theorem revertMessage (msg : Word) (s : Evm.State) :
    Evm.revert Word.zero (Word.ofNatModulo 32) (messageState msg s) =
      .halt (.revert (Evm.wordBytes msg)) (messageState msg s) := by
  have read : Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32 = Evm.wordBytes msg := by
    unfold Evm.writeWord
    rw [← Evm.wordBytes_length msg, Evm.readBytes_writeBytes]
  change Evm.Result.halt (.revert (Evm.readBytes (Evm.writeWord s.memory 0 msg) 0 32))
      { messageState msg s with memorySize := max (max s.memorySize 32) 32 } = _
  rw [read, Nat.max_assoc, Nat.max_self]
  rfl

/-- Zero the next `n` slots, beginning at `start + i` modulo the word width. -/
def clearFrom (start : Word) : Nat → Word → Evm.State → Evm.State
  | 0, _, s => s
  | n + 1, i, s => clearFrom start n (i.add (Word.ofNatModulo 1)) (Evm.sstore (start.add i) Word.zero s)

private abbrev cell (x : Word) : Cell := ⟨.word, some (.word x), none⟩

/-- The loop's environment, written as a term since a definition over loaded constants would need code. -/
local macro "clearEnv " n:term:max : term =>
  `(([(localId 2, ⟨$n + 2⟩), (localId 1, ⟨$n + 1⟩), (localId 0, ⟨$n⟩)] : Environment))

/-- The loop of `clear` from its condition on, in the same form. -/
local macro "clearLoop " p:term:max n:term:max : term =>
  `((evalLoop ⟨$p, Clear.context2 $p, Clear.evidence, Clear.source, clearEnv $n⟩
      ⟨⟨Sol.TestStd.std.clear.id, 4⟩⟩ [] [statement 10, statement 18] : EvalM StatementResult))

variable {p : Program} (ext : Sol.TestStd.program.Extends p)
include ext

@[solcore_law] theorem eqWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p EqWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (Evm.eq a b h.evm))) h.evm := by
  solcore_opcode EqWord at 0

@[solcore_law] theorem ltWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p LtWord.instantiation [] [.word a, .word b]) h
      (.ok (.word (if a < b then Word.ofNatModulo 1 else Word.zero))) h.evm := by
  have lt : Evm.lt a b h.evm = if a < b then Word.ofNatModulo 1 else Word.zero := by
    unfold Evm.lt; by_cases c : a < b <;> simp [c] <;> rfl
  solcore_opcode LtWord at 0 [lt]

@[solcore_law] theorem addWord_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p AddWord.instantiation [] [.word a, .word b]) h (.ok (.word (a.add b))) h.evm := by
  solcore_opcode AddWord at 0 [Evm.add]

@[solcore_law] theorem sload_law (k : Word) (h : Heap) :
    CallOutcome (applyFunction p Sload.instantiation [] [.word k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  solcore_opcode Sload at 0 [Evm.sload]

@[solcore_law] theorem sstore_law (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p Sstore.instantiation [] [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_opcode (maxSteps := 100000) Sstore at 0

@[solcore_law] theorem fail_law (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Fail.instantiation [] [.word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_opcode Fail at 0 [storeMessage, revertMessage]

@[solcore_law] theorem flip_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p Flip.instantiation [] [.bool b]) h (.ok (.bool (!b))) h.evm := by
  cases b <;> solcore_run Flip

@[solcore_law] theorem nonzero_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p Nonzero.instantiation [] [.word w]) h
      (.ok (.bool (decide (w ≠ Word.zero)))) h.evm := by
  by_cases zero : w = Word.zero <;> solcore_run Nonzero [zero]

@[solcore_law] theorem both_law (a b : Bool) (h : Heap) :
    CallOutcome (applyFunction p Both.instantiation [] [.bool a, .bool b]) h (.ok (.bool (a && b))) h.evm := by
  cases a <;> cases b <;> solcore_run Both

@[solcore_law] theorem sameWord_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (SameWord.body p) [] [.word a, .word b]) h
      (.ok (.bool (decide (Evm.eq a b h.evm ≠ Word.zero)))) h.evm := by
  solcore_run SameWord

@[solcore_law] theorem differ_law (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Differ.instantiation Differ.evidence [.word a, .word b]) h
      (.ok (.bool (!decide (Evm.eq a b h.evm ≠ Word.zero)))) h.evm := by
  solcore_run Differ

@[solcore_law] theorem putSlot_law (k v : Word) (h : Heap) :
    CallOutcome (invokeBody p (PutSlot.body p) [] [slotValue k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  solcore_run PutSlot [wrapped]

/-- The loop keeps its three live variables in front of every private callee suffix. -/
private theorem clear_loop (below : List Cell) (start count : Word) :
    ∀ (n : Nat) (i : Word), i.val + n = count.val → ∀ tail s,
      ∃ suffix, (clearLoop p below.length).outcome
        ⟨below ++ (cell start :: cell count :: cell i :: tail), s⟩ =
          some (.ok (Clear.context2 p, .fallthrough (clearEnv below.length)),
            ⟨below ++ suffix, clearFrom start n i s⟩) := by
  intro n
  induction n with
  | zero =>
    intro i bound tail s
    have done_ : ¬ i < count := by change ¬ i.val < count.val; omega
    rw [evalLoop_round]
    solcore_step Clear at p [clearFrom, done_, cell]
  | succ n ih =>
    intro i bound tail s
    have less : i < count := by change i.val < count.val; omega
    have one : Word.ofNatModulo 1 ≠ Word.zero := by decide
    have next : (i.add (Word.ofNatModulo 1)).val + n = count.val := by
      have room : i.val + 1 < Core.wordModulus := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt less) count.isLt
      simp only [Word.add, Word.ofNatModulo, Fin.val_add]
      rw [Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt room]
      omega
    rw [evalLoop_round]
    solcore_step Clear at p [clearFrom, less, cell, one, Tactic.write_append, List.set]
    apply ih _ next

@[solcore_law] theorem clear_law (start count : Word) (h : Heap) :
    CallOutcome (applyFunction p Clear.instantiation [] [.word start, .word count]) h (.ok .unit)
      (clearFrom start count.val Word.zero h.evm) := by
  obtain ⟨suffix, run⟩ :=
    clear_loop ext h.cells start count count.val Word.zero (by change 0 + count.val = _; omega) [] h.evm
  simp only [cell, TypeSystem.Ty.word] at run
  solcore_run Clear [run]

@[solcore_law] theorem check_false (msg : Word) (h : Heap) :
    CallOutcome (applyFunction p Check.instantiation [] [.bool false, .word msg]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes msg))))) (messageState msg h.evm) := by
  solcore_run Check

@[solcore_law] theorem checked_law (n lo hi : Int) (h : Heap) (lower : lo ≤ n) (upper : n ≤ hi) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.ok (.word (Word.ofIntModulo n))) h.evm := by
  solcore_run Checked [Int.not_lt.mpr lower, Int.not_lt.mpr upper]

@[solcore_law] theorem checked_overflow (n lo hi : Int) (h : Heap) (out : n < lo ∨ hi < n) :
    CallOutcome (applyFunction p Checked.instantiation [] [.integer n, .integer lo, .integer hi]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  by_cases below : n < lo
  · solcore_run Checked [below]
  · solcore_run Checked [below, out.resolve_left below]

@[solcore_law] theorem int8_fromInteger_law (n : Int) (h : Heap) (lo : -128 ≤ n) (hi : n ≤ 127) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.ok (wrapped Sol.TestStd.std.int8.id (Word.ofIntModulo n))) h.evm := by
  solcore_run Int8FromInteger [lo, hi, wrapped]

@[solcore_law] theorem int8_fromInteger_overflow (n : Int) (h : Heap) (out : n < -128 ∨ 127 < n) :
    CallOutcome (invokeBody p (Int8FromInteger.body p) [] [.integer n]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes (Word.ofNatModulo 0x11))))))
      (messageState (Word.ofNatModulo 0x11) h.evm) := by
  solcore_run Int8FromInteger [out]

@[solcore_law] theorem invoke_fault_law (code : Word) (small : code.val < 256) (h : Heap) :
    CallOutcome (invokeBody p (Invoke.body p) [] [.builtin ⟨.panic⟩, .word code]) h
      (.error (.fault (.panic (UInt8.ofNat code.val)))) h.evm := by
  solcore_run Invoke [small]

@[solcore_law] theorem invokeWord_law (fn : GlobalFunction) (x v : Word) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.ok (.word v)) (effect h.evm)) (h : Heap) :
    CallOutcome (invokeBody p (InvokeWord.body p) [] [.global fn, .word x]) h (.ok (.word v)) (effect h.evm) := by
  solcore_run InvokeWord

@[solcore_law] theorem invokeWord_fault (fn : GlobalFunction) (x : Word) (reason : SemanticFault)
    (effect : Evm.State → Evm.State) (callback : ∀ h : Heap, CallOutcome
      (applyFunction p fn.instantiation fn.evidence [.word x]) h (.error (.fault reason)) (effect h.evm)) (h : Heap) :
    CallOutcome (invokeBody p (InvokeWord.body p) [] [.global fn, .word x]) h (.error (.fault reason)) (effect h.evm) := by
  solcore_run InvokeWord

/-- The callback's result passes through in whatever state the callback leaves. -/
theorem relay_law (fn : GlobalFunction) (x v : Word) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.ok (.word v)) (effect h.evm)) (h : Heap) :
    CallOutcome (applyFunction p Relay.instantiation Relay.evidence [.global fn, .word x]) h
      (.ok (.word v)) (effect h.evm) := by
  have invoked := invokeWord_law ext fn x v effect callback
  solcore_run Relay

theorem relay_fault (fn : GlobalFunction) (x : Word) (reason : SemanticFault) (effect : Evm.State → Evm.State)
    (callback : ∀ h : Heap, CallOutcome (applyFunction p fn.instantiation fn.evidence [.word x]) h
      (.error (.fault reason)) (effect h.evm)) (h : Heap) :
    CallOutcome (applyFunction p Relay.instantiation Relay.evidence [.global fn, .word x]) h
      (.error (.fault reason)) (effect h.evm) := by
  have invoked := invokeWord_fault ext fn x reason effect callback
  solcore_run Relay

/-- The forwarding call keeps any postcondition the callback meets from the caller's cells on. -/
theorem InvokeWord.call (fn : GlobalFunction) (x : Value) (s : Evm.State) (post : Except Stop Value → Heap → Prop)
    {saved : List Cell} (cb : CallFrom saved (applyFunction p fn.instantiation fn.evidence [x]) s post) :
    CallFrom saved (invokeBody p (InvokeWord.body p) [] [.global fn, x]) s post := by
  intro cells prior
  solcore_run InvokeWord
  solcore_obtain_call cb preserving prior as r k eqn post
  rw [eqn]
  cases r <;> exact ⟨_, _, rfl, post⟩

@[solcore_law] theorem concatLit_law (a b : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p ConcatLit.instantiation [] [.string a, .string b]) h (.ok (.string (a ++ b))) h.evm := by
  solcore_run ConcatLit

@[solcore_law] theorem strlenLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p StrlenLit.instantiation [] [.string bs]) h
      (.ok (.word (Word.ofNatModulo bs.length))) h.evm := by
  solcore_run StrlenLit

@[solcore_law] theorem keccakLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p KeccakLit.instantiation [] [.string bs]) h (.ok (.word (Evm.hashBytes bs))) h.evm := by
  solcore_run KeccakLit

@[solcore_law] theorem keccakWordLit_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p KeccakWordLit.instantiation [] [.word w]) h
      (.ok (.word (Evm.hashBytes (Evm.wordBytes w)))) h.evm := by
  solcore_run KeccakWordLit

@[solcore_law] theorem invokeKeccakLit_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (invokeBody p (InvokeKeccakLit.body p) [] [.global ⟨KeccakLit.instantiation, []⟩, .string bs]) h
      (.ok (.word (Evm.hashBytes bs))) h.evm := by
  solcore_run InvokeKeccakLit

@[solcore_law] theorem revertLit_law (bs : Evm.Bytes) (fits : bs.length < Core.wordModulus) (h : Heap) :
    CallOutcome (applyFunction p RevertLit.instantiation [] [.string bs]) h
      (.error (.fault (.halted (.revert bs)))) (Evm.StringMemory.revertState bs h.evm) := by
  solcore_run RevertLit [fits]

end Solcore.Prove.Tactic.Test.Fixture
