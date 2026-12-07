import Solcore.SourceSemantics.Dynamic.Fault
import Solcore.SourceSemantics.Dynamic.Preservation
import Solcore.Evm.Yul.Equations

/-!
# Assembly statement tests

Derivations of the assembly statement's two rules for blocks over storage: a block that runs to
its end, a block that ends the frame, and a block the Yul evaluator refuses, which has no
derivation. The statement lists three locals: two hold words and the third is uninitialized.
-/

set_option autoImplicit false

namespace Tests.SourceSemanticsAssembly

open Solcore Solcore.Frontend SourceInference
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic
open Solcore.Core (Word)
open Solcore.Evm (Halt sstore)
open Solcore.Evm.Yul (Block Expr Frame)

variable (owner : Resolved.DeclarationId)

private def slot : Resolved.LocalId := ⟨owner, 0⟩
private def value : Resolved.LocalId := ⟨owner, 1⟩
private def out : Resolved.LocalId := ⟨owner, 2⟩

private def locals : List Resolved.LocalId := [slot owner, value owner, out owner]

private def environment : Dynamic.Environment :=
  [(slot owner, ⟨0⟩), (value owner, ⟨1⟩), (out owner, ⟨2⟩)]

/-- `slot` and `value` hold words; `out` is declared and not yet written. -/
private def before (slotWord valueWord : Word) (state : Evm.State) : Dynamic.Heap :=
  { cells := [⟨.word, some (.word slotWord), none⟩, ⟨.word, some (.word valueWord), none⟩,
      ⟨.word, none, none⟩]
    evm := state }

private abbrev src (binder : Nat) : Expr := .var (.source binder)
private abbrev zero : Expr := .lit (.word (Word.ofNatModulo 0))

private def store : Solcore.Evm.Yul.Stmt :=
  .expr (.call (.opcode .sstore) (.cons (src 0) (.cons (src 1) .nil)))

/-- `sstore(slot, value)  out := sload(slot)`. -/
private def roundtrip : Block :=
  .cons store (.cons (.assign [.source 2] (.call (.opcode .sload) (.cons (src 0) .nil))) .nil)

/-- `sstore(slot, value)  revert(0, 0)`. -/
private def storeThenRevert : Block :=
  .cons store (.cons (.expr (.call (.opcode .revert) (.cons zero (.cons zero .nil)))) .nil)

/-- `slot := out`, which reads the local that has no word yet. -/
private def readsUninitialized : Block :=
  .cons (.assign [.source 0] (src 2)) .nil

private def words (slotWord valueWord : Word) : List (Option Word) :=
  [some slotWord, some valueWord, none]

private theorem locals_resolved :
    AssemblyLocals (environment owner) (locals owner) [⟨0⟩, ⟨1⟩, ⟨2⟩] :=
  .cons .head
    (.cons (.tail (by intro same; cases same) .head)
      (.cons (.tail (by intro same; cases same) (.tail (by intro same; cases same) .head)) .nil))

private theorem words_read (slotWord valueWord : Word) (state : Evm.State) :
    AssemblyReads (before slotWord valueWord state) [⟨0⟩, ⟨1⟩, ⟨2⟩] (words slotWord valueWord) :=
  .cons ⟨.head⟩ (.word rfl)
    (.cons ⟨.tail .head⟩ (.word rfl) (.cons ⟨.tail (.tail .head)⟩ (.uninitialized rfl) .nil))

private theorem roundtrip_run (fuel : Nat) (slotWord valueWord : Word) (state : Evm.State) :
    roundtrip.run fuel (assemblySource (words slotWord valueWord)) state =
      .done (Solcore.Evm.update (assemblySource (words slotWord valueWord)) 2 (some valueWord))
        (sstore slotWord valueWord state) := by
  simp [roundtrip, store, Frame.read, assemblySource, words]

private theorem revert_run (fuel : Nat) (slotWord valueWord : Word) (state : Evm.State) :
    storeThenRevert.run fuel (assemblySource (words slotWord valueWord)) state =
      .halt (.revert []) (sstore slotWord valueWord state) := by
  simp [storeThenRevert, store, Frame.read, assemblySource, words, Solcore.Evm.revert,
    Solcore.Evm.withMemory, Word.ofNatModulo]

private theorem uninitialized_run (fuel : Nat) (slotWord valueWord : Word) (state : Evm.State) :
    readsUninitialized.run fuel (assemblySource (words slotWord valueWord)) state =
      .refused (.unknownVar (.source 2)) := by
  simp [readsUninitialized, Frame.read, assemblySource, words]

/-- The heap the round trip leaves: `out` holds the stored word and the state has the write. -/
private def after (slotWord valueWord : Word) (state : Evm.State) : Dynamic.Heap :=
  { cells := [⟨.word, some (.word slotWord), none⟩, ⟨.word, some (.word valueWord), none⟩,
      ⟨.word, some (.word valueWord), none⟩]
    evm := sstore slotWord valueWord state }

/-- The success rule: the block reads two initialized locals, writes storage and gives the
uninitialized local its word. -/
theorem roundtrip_executes (slotWord valueWord : Word) (state : Evm.State) :
    AssemblyExecutes (environment owner) (before slotWord valueWord state) (locals owner)
      roundtrip (after slotWord valueWord state) := by
  refine .intro (fuel := 0) (locals_resolved owner) (words_read slotWord valueWord state)
    (roundtrip_run 0 slotWord valueWord state) ?_
  exact .write (word := slotWord) rfl (.intro ⟨.head⟩ .head)
    (.write (word := valueWord) rfl (.intro ⟨.tail .head⟩ (.tail .head))
      (.write (word := valueWord) rfl (.intro ⟨.tail (.tail .head)⟩ (.tail (.tail .head)))
        .nil))

/-- The halt rule: the heap keeps its cells and has the storage written before the `revert`. -/
theorem revert_halts (slotWord valueWord : Word) (state : Evm.State) :
    AssemblyHalts (environment owner) (before slotWord valueWord state) (locals owner)
      storeThenRevert (.revert [])
      { before slotWord valueWord state with evm := sstore slotWord valueWord state } :=
  .intro (fuel := 0) (locals_resolved owner) (words_read slotWord valueWord state)
    (revert_run 0 slotWord valueWord state)

/-- The round trip has no other result heap. -/
theorem roundtrip_result (slotWord valueWord : Word) (state : Evm.State) {result : Dynamic.Heap}
    (executes : AssemblyExecutes (environment owner) (before slotWord valueWord state)
      (locals owner) roundtrip result) :
    result = after slotWord valueWord state :=
  executes.functional (roundtrip_executes owner slotWord valueWord state)

/-- The round trip does not end the frame. -/
theorem roundtrip_not_halts (slotWord valueWord : Word) (state : Evm.State) {reason : Halt}
    {halted : Dynamic.Heap} :
    ¬ AssemblyHalts (environment owner) (before slotWord valueWord state) (locals owner)
      roundtrip reason halted :=
  (roundtrip_executes owner slotWord valueWord state).not_halts

/-- The reverting block has one reason and one heap. -/
theorem revert_result (slotWord valueWord : Word) (state : Evm.State) {reason : Halt}
    {halted : Dynamic.Heap}
    (halts : AssemblyHalts (environment owner) (before slotWord valueWord state) (locals owner)
      storeThenRevert reason halted) :
    reason = .revert [] ∧ halted.evm = sstore slotWord valueWord state ∧
      halted.cells = (before slotWord valueWord state).cells := by
  obtain ⟨sameReason, sameHeap⟩ :=
    halts.functional (revert_halts owner slotWord valueWord state)
  subst sameReason
  subst sameHeap
  exact ⟨rfl, rfl, rfl⟩

/-- A block that reads a local with no word is refused by the Yul evaluator at every fuel, so
neither rule has a derivation for it. -/
theorem uninitialized_read_stuck (slotWord valueWord : Word) (state : Evm.State) :
    (∀ result, ¬ AssemblyExecutes (environment owner) (before slotWord valueWord state)
      (locals owner) readsUninitialized result) ∧
    (∀ reason halted, ¬ AssemblyHalts (environment owner) (before slotWord valueWord state)
      (locals owner) readsUninitialized reason halted) := by
  constructor
  · intro result executes
    cases executes with
    | intro resolved reads run _ =>
        have sameLocations := resolved.functional (locals_resolved owner)
        subst sameLocations
        have sameWords := reads.functional (words_read slotWord valueWord state)
        subst sameWords
        rw [uninitialized_run] at run
        cases run
  · intro reason halted halts
    cases halts with
    | intro resolved reads run =>
        have sameLocations := resolved.functional (locals_resolved owner)
        subst sameLocations
        have sameWords := reads.functional (words_read slotWord valueWord state)
        subst sameWords
        rw [uninitialized_run] at run
        cases run

/-! ## The statement rules -/

variable (span : Syntax.SourceSpan)

private def statementId : StatementId := ⟨⟨owner, 0⟩⟩

private def node (block : Block) : StatementNode :=
  { id := statementId owner, span := span, type := .unit, form := .assembly (locals owner) block }

/-- A source whose one statement is the assembly statement. -/
private def source (block : Block) : TypedSource :=
  { owner := owner, inputs := [], roots := [.statement (statementId owner)]
    nodes := [.statement (node owner span block)] }

private theorem contains (block : Block) :
    ContainsStatement (source owner span block) (statementId owner) (node owner span block) :=
  ⟨List.mem_cons_self, rfl⟩

/-- Static typing asks for the listed locals at `word` and nothing about the block. -/
theorem statement_typed (block : Block) (control : ControlContext)
    (context : SourceSemantics.Context)
    (locals_word : ∀ listed, listed ∈ locals owner →
      context.LocalLookup listed (TypeSystem.Scheme.mono .word)) :
    StatementHasType (source owner span block) control context (statementId owner) context
      { type := .unit, hasValue := false, sawReturn := false, control := .ordinary .unit } :=
  .assembly (contains owner span block) rfl locals_word rfl

/-- The statement falls through with the block's heap. -/
theorem statement_executes (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (evidence : EvidenceEnvironment) (slotWord valueWord : Word) (state : Evm.State) :
    StatementExecutes program context evidence (source owner span roundtrip) (environment owner)
      (before slotWord valueWord state) (statementId owner) context
      (.fallthrough (environment owner)) (after slotWord valueWord state) :=
  .assembly (contains owner span roundtrip) rfl (roundtrip_executes owner slotWord valueWord state)

/-- The statement faults with the block's reason for ending the frame. -/
theorem statement_halts (program : SourceSemantics.Program) (context : SourceSemantics.Context)
    (evidence : EvidenceEnvironment) (slotWord valueWord : Word) (state : Evm.State) :
    StatementFaults program context evidence (source owner span storeThenRevert)
      (environment owner) (before slotWord valueWord state) (statementId owner)
      (.halted (.revert []))
      { before slotWord valueWord state with evm := sstore slotWord valueWord state } :=
  .assemblyHalts (contains owner span storeThenRevert) rfl
    (revert_halts owner slotWord valueWord state)

/-- A well typed heap stays well typed: the block writes words to cells at `word`. -/
theorem roundtrip_heap_typed (context : SourceSemantics.Context) (slotWord valueWord : Word)
    (state : Evm.State)
    (agrees : EnvironmentAgrees (before slotWord valueWord state) context.locals
      (environment owner))
    (heap_typed : HeapWellTyped context (before slotWord valueWord state))
    (locals_word : ∀ listed, listed ∈ locals owner →
      context.LocalLookup listed (TypeSystem.Scheme.mono .word)) :
    HeapWellTyped context (after slotWord valueWord state) :=
  (roundtrip_executes owner slotWord valueWord state).wellTyped agrees heap_typed locals_word

end Tests.SourceSemanticsAssembly
