import Solcore.Prove.Determinism.ExclusionFamily
import Solcore.Prove.Load.Admission.Certificate

/-! A numbered source body exercising all seven primitives, including a heap-changing operand. -/
namespace Solcore.Prove.Determinism.Test.Strings

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic
open Core (Word)
local instance : FormAdmission := .withFaults

private def owner : Resolved.DeclarationId := ⟨⟨.main, ⟨[⟨"strings", by decide⟩], by decide⟩⟩, 0⟩
private def span : Syntax.SourceSpan := ⟨⟨.main, "strings.sol"⟩, 0, 0⟩

private def prim (i : Nat) (op : StringPrim) (args : List ExpressionNode) : ExpressionNode :=
  { id := ⟨⟨owner, i⟩⟩, span, type := op.result, form := .stringPrim op (args.map (·.id)) }

private def left := prim 0 (.literal [0]) []
private def right := prim 1 (.literal [0xff]) []
private def joined := prim 2 .concat [left, right]
private def size := prim 3 .length [joined]
private def digest := prim 4 .keccak [joined]
private def allocation := prim 5 .allocWord [joined]
private def pointerHash := prim 6 .keccakWord [allocation]
private def reverted := prim 7 .revert [joined]

private def statement (i : Nat) (expr : ExpressionNode) : StatementNode :=
  { id := ⟨⟨owner, i⟩⟩, span, type := .unit, form := .expression expr.id true }

private def body : BodyDefinition :=
  let exprs := [left, right, joined, size, digest, allocation, pointerHash, reverted]
  let stmts := [statement 8 size, statement 9 digest, statement 10 pointerHash, statement 11 reverted]
  { owner, type := .function .unit .unit, resultType := .unit, solvedRequirements := [],
    source := ⟨owner, [], stmts.map (fun s => .statement s.id),
      exprs.map Node.expression ++ stmts.map Node.statement⟩ }

private theorem numbered : Load.Numbered body.solvedRequirements body.source := ⟨rfl, rfl⟩
example : @definitionOK .successOnly body := rfl
example : @definitionOK .withFaults body := numbered.faultDefinitionOK body rfl

private def program : Program :=
  { signatures := { functions := [], implRules := [], traits := [], implementations := [], dataTypes := [], contracts := [] },
    functions := [⟨body⟩], methods := [] }
private abbrev ctx := declarationContext program.signatures owner [] [] []
private theorem catalog : FaultCatalog program := .of_programOK rfl
private theorem frame : CoveredFrame program ctx [] body.source := by
  refine ⟨⟨rfl, rfl, List.nodup_nil⟩, ?_, ?_⟩
  · intro _ _ lookup; cases lookup
  · intro _ mem; cases mem
private theorem laws : ExclusionLaws program where
  method _ first _ := by cases first; exact nomatch (by assumption : _ ∈ program.signatures.implementations)
  fromInteger _ _ first _ := by cases first; exact nomatch (by assumption : _ ∈ program.signatures.implementations)

private abbrev Expr := ExpressionEvaluates program ctx [] body.source []
private abbrev Args := ExpressionsEvaluate program ctx [] body.source []
private abbrev Raw (h : Heap) (n : ExpressionNode) :=
  ExpressionFormEvaluates program ctx [] body.source [] h n.form n.requirements n.coercions
private abbrev Bad (h : Heap) (n : ExpressionNode) :=
  ExpressionFormFaults program ctx [] body.source [] h n.form n.requirements n.coercions
private abbrev payload : Evm.Bytes := [0, 0xff]
private abbrev w := Word.ofNatModulo

private theorem occurrence {n : ExpressionNode} (found : body.source.lookupExpression? n.id = some n)
    (run : Raw h n v k) (path : n.coercions = []) : Expr h n.id v k :=
  .intro (lookupExpression?_sound found) run (by rw [path]; exact .nil)

private theorem concatRun (h : Heap) : Raw h joined (.string payload) h := by
  have a : Expr h left.id (.string [0]) h :=
    occurrence (n := left) rfl (.stringPrim rfl .nil (StringPrim.literal_applies _ _)) rfl
  have b : Expr h right.id (.string [0xff]) h :=
    occurrence (n := right) rfl (.stringPrim rfl .nil (StringPrim.literal_applies _ _)) rfl
  exact .stringPrim rfl (.cons a (.cons b .nil)) (StringPrim.concat_applies _ _ _)

private theorem joinedArgs (h : Heap) : Args h [joined.id] [.string payload] h :=
  .cons (occurrence (n := joined) rfl (concatRun h) rfl) .nil

private theorem checkedRun {n : ExpressionNode} (found : body.source.lookupExpression? n.id = some n)
    (hp : heapOK h) (run : Raw h n v k) :
    (valueOK v ∧ heapOK k) ∧ Compared (Raw h n) (Bad h n) v k :=
  ⟨form_preserves catalog.bodies run frame.source hp, (exclusionFamily catalog laws).form frame hp
    (admittedForm_of_contains frame.source (lookupExpression?_sound found)) run⟩

example (h : Heap) (hp : heapOK h) :
    (valueOK (.string payload) ∧ heapOK h) ∧ Compared (Raw h joined) (Bad h joined) (.string payload) h :=
  checkedRun (n := joined) rfl hp (concatRun h)

example (h : Heap) (hp : heapOK h) :
    Agrees (Raw h size) (.word (w 2)) h ∧
    Compared (Raw h digest) (Bad h digest) (.word (Evm.hashBytes payload)) h := by
  have lengthRun : Raw h size (.word (w 2)) h := .stringPrim rfl (joinedArgs h) (StringPrim.length_applies _ _)
  have hashRun : Raw h digest (.word (Evm.hashBytes payload)) h :=
    .stringPrim rfl (joinedArgs h) (StringPrim.keccak_applies _ _)
  exact ⟨(successFamily catalog.success laws.selection).form frame.success (heapOK_success hp) rfl lengthRun,
    (checkedRun (n := digest) rfl hp hashRun).2⟩

/-- Hashing the returned pointer keeps the allocation's terminal heap, including the advanced pointer. -/
example (h : Heap) (hp : heapOK h) (ptr : Evm.readWord h.evm.memory 64 = w 128) :
    ∃ k, Evm.readWord k.evm.memory 64 = w 192 ∧ heapOK k ∧
      Raw h pointerHash (.word (Evm.hashBytes (Evm.wordBytes (w 128)))) k ∧
      Compared (Raw h pointerHash) (Bad h pointerHash) (.word (Evm.hashBytes (Evm.wordBytes (w 128)))) k := by
  obtain ⟨t, done, _, _, next, _⟩ := Evm.StringMemory.allocationLayout payload h.evm (w 128) ptr (by decide) (by decide)
  have alloc : Raw h allocation (.word (w 128)) {h with evm := t} :=
    .stringPrim rfl (joinedArgs h) (StringPrim.allocWord_applies done)
  have run : Raw h pointerHash (.word (Evm.hashBytes (Evm.wordBytes (w 128)))) {h with evm := t} :=
    .stringPrim rfl (.cons (occurrence (n := allocation) rfl alloc rfl) .nil) (StringPrim.keccakWord_applies _ _)
  have checked := checkedRun (n := pointerHash) rfl hp run
  exact ⟨_, next, checked.1.2, run, checked.2⟩

/-- The successful operand list fixes the bytes and the entire heap of every revert. -/
example (h : Heap) (hp : heapOK h) :
    ∃ k, Bad h reverted (.halted (.revert payload)) k ∧ k.cells = h.cells ∧
      Agrees (Bad h reverted) (.halted (.revert payload)) k := by
  obtain ⟨k, halt, cells⟩ := StringPrim.revertFault payload h (by decide) (by decide)
  have bad : Bad h reverted (.halted (.revert payload)) k := .stringPrimHalts rfl (joinedArgs h) halt
  have children : Determines (Args h [joined.id]) (ExpressionsFault program ctx [] body.source [] h [joined.id]) :=
    (exclusionFamily catalog laws).expressions frame hp
  have unique : Unique (Bad h reverted) := FaultForms.stringPrim_fault_functional
    (fun run => children run) (fun fault => ((children (joinedArgs h)).safe fault).elim)
  exact ⟨k, bad, cells, unique bad⟩

private def lastAddress := w (Core.wordModulus - 1)
private def high : Heap := {evm := {memory := Evm.writeWord (fun _ => 0) 64 lastAddress}}
private def afterLoad := {high.evm with memorySize := 96}

/-- The pointer load succeeds, the header store halts, and the word hash propagates that heap. -/
example : Bad high pointerHash (.halted .invalid) {high with evm := afterLoad} ∧
    ∀ v k, ¬ Raw high pointerHash v k := by
  have load : Evm.mload (w 64) high.evm = .next (some lastAddress) afterLoad := by
    change Evm.Result.next (some (Evm.readWord (Evm.writeWord _ 64 lastAddress) 64)) _ = _
    rw [Evm.readWord_writeWord]
    rfl
  have halt : Evm.StringMemory.allocWord payload high.evm = .halt .invalid afterLoad := by
    unfold Evm.StringMemory.allocWord
    rw [load]
    rfl
  have alloc : Bad high allocation (.halted .invalid) {high with evm := afterLoad} :=
    .stringPrimHalts rfl (joinedArgs high) (StringPrim.allocWord_halts halt)
  have bad : Bad high pointerHash (.halted .invalid) {high with evm := afterLoad} :=
    .stringPrimArguments rfl (.head (.form (lookupExpression?_sound (node := allocation) rfl) alloc))
  exact ⟨bad, fun _ _ run => (checkedRun (n := pointerHash) rfl rfl run).2.safe bad⟩

end Solcore.Prove.Determinism.Test.Strings
