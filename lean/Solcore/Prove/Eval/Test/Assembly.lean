import Solcore.Prove.Eval.Test.AssemblyBodies
import Solcore.Evm.Yul.Equations

/-! Symbolic call laws for the six std assembly wrappers. `callOutcome_of_append` in the
proof layer turns each exhibited suffix into its `CallOutcome`. -/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Assembly

open Frontend SourceInference SourceSemantics Dynamic
open Core (Word)

abbrev Call (f : Wrapper) (args : List Value) := applyFunction program f.instantiation [] args

abbrev Leaves (action : EvalM Value) (h : Heap) (result : Except Stop Value) (state : Evm.State) :=
  ∃ fresh, action.outcome h = some (result, ⟨h.cells ++ fresh, state⟩)

private abbrev cell (w : Word) : Cell := ⟨.word, some (.word w), none⟩

private theorem lookupLet (f : Wrapper) (word : f.returnsWord = true) :
    f.source.lookupStatement? (f.sid 0) = some f.letNode := by cases f <;> cases word <;> rfl
private theorem lookupWordAssembly (f : Wrapper) (word : f.returnsWord = true) :
    f.source.lookupStatement? (f.sid 1) = some f.assemblyNode := by cases f <;> cases word <;> rfl
private theorem lookupReturn (f : Wrapper) (word : f.returnsWord = true) :
    f.source.lookupStatement? (f.sid 2) = some f.returnNode := by cases f <;> cases word <;> rfl
private theorem lookupResult (f : Wrapper) (word : f.returnsWord = true) :
    f.source.lookupExpression? f.resultId = some f.resultNode := by cases f <;> cases word <;> rfl
private theorem lookupUnitAssembly (f : Wrapper) (unit : f.returnsWord = false) :
    f.source.lookupStatement? (f.sid 0) = some f.assemblyNode := by cases f <;> cases unit <;> rfl

private theorem result_unit (f : Wrapper) (unit : f.returnsWord = false) :
    f.body.resultType = .unit := by cases f <;> cases unit <;> rfl

private theorem source_inputs (f : Wrapper) : f.source.inputs = f.inputs := rfl

private theorem let_form (f : Wrapper) : f.letNode.form = .letDecl f.resultBinder none := rfl
private theorem assembly_form (f : Wrapper) : f.assemblyNode.form = .assembly f.locals f.block := rfl
private theorem return_form (f : Wrapper) : f.returnNode.form = .returnStmt (some f.resultId) := rfl

private theorem binder_id (f : Wrapper) (i : Nat) (name : String) :
    (f.binder i name).id = f.localId i := rfl
private theorem binder_type (f : Wrapper) (i : Nat) (name : String) :
    (f.binder i name).scheme.body = .word := rfl
private theorem result_id (f : Wrapper) : f.resultBinder.id = f.localId f.inputs.length := rfl
private theorem result_type (f : Wrapper) : f.resultBinder.scheme.body = .word := rfl

-- Keep the source and the contexts named while opening the source statements.
local macro "open_call" f:term " with " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Call, applyFunction_of_instance (Wrapper.instance_found $f),
    invokeBody_of_facts (Wrapper.covers $f) (Wrapper.roots_eq $f) (Wrapper.params $f),
    Wrapper.source_eq, source_inputs, Wrapper.inputs, Wrapper.roots, Wrapper.returnsWord,
    allocateBinders, allocate, allocateCell, binder_id, binder_type, result_id, result_type,
    evalFunctionStatements_cons, assembly_form, require_some, test_true,
    ↓EvalM.outcome_bind, ↓EvalM.outcome_map, EvalM.outcome_pure, EvalM.outcome_get, EvalM.outcome_set, $facts,*])

local macro "open_word_call" f:term : tactic =>
  `(tactic| open_call $f with [evalStatement_of_lookup (lookupLet $f rfl),
    evalStatement_of_lookup (lookupWordAssembly $f rfl),
    evalFunctionStatements_last (lookupReturn $f rfl), evalStatement_of_lookup (lookupReturn $f rfl),
    let_form, return_form, ↓evalStatementForm_letUninitialized (Wrapper.let_extends $f),
    evalStatementForm_returnValue, evalExpression_of_lookup (lookupResult $f rfl),
    Wrapper.resultNode, evalForm_reference, evalReference, evalLocal, evalCoercions,
    ownedRequirements?, coercionRequirementIds, lookupLocal?, readCell?_fresh, readCell?_fresh_zero])

local macro "open_unit_call" f:term : tactic =>
  `(tactic| open_call $f with [evalFunctionStatements_last (lookupUnitAssembly $f rfl),
    evalStatement_of_lookup (lookupUnitAssembly $f rfl), result_unit $f rfl])

private abbrev twoCells (a b : Word) := [cell a, cell b]
private abbrev resultSlot : Cell := ⟨.word, none, none⟩

private abbrev twoLocations (h : Heap) : List Location :=
  [⟨h.cells.length⟩, ⟨h.cells.length + 1⟩]
private abbrev threeLocations (h : Heap) : List Location :=
  [⟨h.cells.length⟩, ⟨h.cells.length + 1⟩, ⟨h.cells.length + 2⟩]

local macro "read_words" : tactic =>
  `(tactic| simp [assemblyReads?, twoLocations, threeLocations, twoCells, List.mapM_cons,
    readCell?_fresh, readCell?_fresh_zero, assemblyCellWord?, cell, resultSlot])

local macro "write_words" h:term:arg state:term:arg : tactic =>
  `(tactic| simp [assemblyStores?, twoLocations, threeLocations, twoCells, Evm.update,
    assemblySource, writeValue?_fresh ⟨($h).cells, $state⟩, writeValue?_fresh_zero ⟨($h).cells, $state⟩,
    cell, resultSlot, List.set])

-- Supply the concrete fresh cells for the two sides of the assembly statement.
local macro "block_done" h:term:arg locs:term:arg before:term:arg after:term:arg
    state:term:arg " using " run:term : tactic =>
  `(tactic| rw [evalStatementForm_assembly_done _
      (before := ⟨($h).cells ++ $before, ($h).evm⟩) (locations := $locs)
      (by rfl) (by read_words) $run,
    assemblyAfter_eq (after := ⟨($h).cells ++ $after, $state⟩) _ (by write_words $h $state)])

local macro "return_word" h:term:arg state:term:arg : tactic =>
  `(tactic| simp [twoCells, cell, require_some, test_true, EvalM.outcome_bind, EvalM.outcome_get,
    EvalM.outcome_pure, readCell?_fresh ⟨($h).cells, $state⟩, lookupLocal?])

local macro "run_yul" facts:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| simp [Wrapper.block, Wrapper.inputs, Wrapper.returnsWord, Wrapper.opcode,
    Evm.Yul.Args.ofList, Evm.Yul.Frame.read, assemblySource, $facts,*])

theorem add (a b : Word) (h : Heap) :
    Leaves (Call .add [.word a, .word b]) h (.ok (.word (a.add b))) h.evm := by
  refine ⟨[cell a, cell b, cell (a.add b)], ?_⟩
  have run : Wrapper.add.block.run 0 (assemblySource [some a, some b, none]) h.evm =
      .done (Evm.update (assemblySource [some a, some b, none]) 2 (some (a.add b))) h.evm := rfl
  open_word_call Wrapper.add
  block_done h (threeLocations h) [cell a, cell b, resultSlot] [cell a, cell b, cell (a.add b)]
    h.evm using run
  return_word h h.evm

theorem sload (k : Word) (h : Heap) :
    Leaves (Call .sload [.word k]) h (.ok (.word (h.evm.storage k))) h.evm := by
  refine ⟨[cell k, cell (h.evm.storage k)], ?_⟩
  have run : Wrapper.sload.block.run 0 (assemblySource [some k, none]) h.evm =
      .done (Evm.update (assemblySource [some k, none]) 1 (some (h.evm.storage k))) h.evm := rfl
  open_word_call Wrapper.sload
  block_done h (twoLocations h) [cell k, resultSlot] [cell k, cell (h.evm.storage k)] h.evm using run
  return_word h h.evm

theorem sstore (k v : Word) (h : Heap) :
    Leaves (Call .sstore [.word k, .word v]) h (.ok .unit) (Evm.sstore k v h.evm) := by
  refine ⟨twoCells k v, ?_⟩
  have run : Wrapper.sstore.block.run 0 (assemblySource [some k, some v]) h.evm =
      .done (assemblySource [some k, some v]) (Evm.sstore k v h.evm) := rfl
  open_unit_call Wrapper.sstore
  block_done h (twoLocations h) (twoCells k v) (twoCells k v) (Evm.sstore k v h.evm) using run
  rfl

theorem mstore (o x : Word) (h : Heap) (final : Evm.State)
    (op : Evm.mstore o x h.evm = .next none final) :
    Leaves (Call .mstore [.word o, .word x]) h (.ok .unit) final := by
  refine ⟨twoCells o x, ?_⟩
  have run : Wrapper.mstore.block.run 0 (assemblySource [some o, some x]) h.evm =
      .done (assemblySource [some o, some x]) final := by run_yul op
  open_unit_call Wrapper.mstore
  block_done h (twoLocations h) (twoCells o x) (twoCells o x) final using run
  rfl

theorem keccak256 (o n : Word) (h : Heap) (hash : Word) (final : Evm.State)
    (op : Evm.keccak256 o n h.evm = .next (some hash) final) :
    Leaves (Call .keccak256 [.word o, .word n]) h (.ok (.word hash)) final := by
  refine ⟨[cell o, cell n, cell hash], ?_⟩
  have run : Wrapper.keccak256.block.run 0 (assemblySource [some o, some n, none]) h.evm =
      .done (Evm.update (assemblySource [some o, some n, none]) 2 (some hash)) final := by run_yul op
  open_word_call Wrapper.keccak256
  block_done h (threeLocations h) [cell o, cell n, resultSlot] [cell o, cell n, cell hash]
    final using run
  return_word h final

theorem revert_ (o n : Word) (h : Heap) (bytes : Evm.Bytes) (final : Evm.State)
    (op : Evm.revert o n h.evm = .halt (.revert bytes) final) :
    Leaves (Call .revert_ [.word o, .word n]) h (.error (.fault (.halted (.revert bytes)))) final := by
  refine ⟨twoCells o n, ?_⟩
  have run : Wrapper.revert_.block.run 0 (assemblySource [some o, some n]) h.evm =
      .halt (.revert bytes) final := by run_yul op
  open_unit_call Wrapper.revert_
  rw [evalStatementForm_assembly_halt _
    (before := ⟨h.cells ++ twoCells o n, h.evm⟩) (locations := twoLocations h)
    (by rfl) (by read_words) run]

end Solcore.Prove.Eval.Test.Assembly
