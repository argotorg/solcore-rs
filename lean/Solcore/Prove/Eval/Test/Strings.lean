import Solcore.Prove.Eval
import Solcore.Prove.Eval.Survey
import Solcore.Prove.Load.Basic

/-! Numbered, single-return function bodies for the string primitives. Calls go through
the function table, including the indirect call to the same byte-valued identity. -/

set_option autoImplicit false
namespace Solcore.Prove.Eval.Test.Strings

open Frontend SourceInference SourceSemantics Dynamic TypeSystem
open Evm (Bytes)
private abbrev w := Core.Word.ofNatModulo

private def id (n : Nat) : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"strings", by decide⟩], by decide⟩⟩, n⟩

private def eid (owner : Resolved.DeclarationId) (n : Nat) : ExpressionId := ⟨⟨owner, n⟩⟩
private abbrev e := eid (id 0)

private def signature (n : Nat) (name : String) (params : List ProgramFunctionParameter)
    (result : Ty) : ProgramFunctionSignature :=
  { id := id n, name, parameters := params, returnTypes := [result], returnComptime := false
    scheme := ⟨[], [], .function (.productMany (params.map (·.type))) result⟩
    source := Load.emptyFunctionDecl }

private def inst (s : ProgramFunctionSignature) : DeclarationInstantiation :=
  { declaration := s.id, parameterSubstitution := [], type := s.scheme.body, predicates := []
    parameterComptime := s.parameterComptime, returnComptime := false }

private abbrev Form := Ty × ExpressionForm

/-- Expressions are numbered in list order. The single root returns the last expression. -/
private def definition (s : ProgramFunctionSignature) (forms : List Form) : FunctionDefinition :=
  let root : StatementId := ⟨⟨s.id, forms.length⟩⟩
  let result := s.returnTypes.headD .unit
  let expressions := forms.zipIdx.map fun ((ty, form), i) => Node.expression
    { id := eid s.id i, span := Load.emptySpan, type := ty, form }
  let inputs := s.parameters.zipIdx.map fun (p, i) =>
    { id := ⟨s.id, i⟩, name := p.name, scheme := .mono p.type : TypedBinder }
  ⟨{ owner := s.id, type := s.scheme.body, resultType := result, solvedRequirements := []
     source := { owner := s.id, inputs, roots := [.statement root], nodes := expressions ++
       [.statement ⟨root, Load.emptySpan, result, .returnStmt (some (eid s.id (forms.length - 1)))⟩] } }⟩

private def echo := signature 1 "echo" [⟨"s", .string, false⟩] .string
private def allocateString := signature 2 "allocateString" [⟨"s", .string, false⟩] .word
private def parameter (s : ProgramFunctionSignature) : Form :=
  (.string, .reference "s" (.local ⟨s.id, 0⟩))

private def memorySignature : ProgramDataSignature :=
  { id := id 3, name := "memory", parameters := [⟨id 3, 0⟩], source := Load.emptyEnumDecl
    constructors := [⟨⟨id 3, 0⟩, "memory", [.word], Load.emptyEnumConstructor⟩] }
private def memoryString : DataConstructorInstantiation :=
  ⟨⟨id 3, 0⟩, [(⟨id 3, 0⟩, .string)], [.word], .nominal (id 3) [.string]⟩

private def program (s : ProgramFunctionSignature) (forms : List Form) : SourceSemantics.Program :=
  { signatures := { functions := [s, echo, allocateString], traits := [], implementations := []
                    implRules := [], dataTypes := [memorySignature], contracts := [] }
    functions := [definition s forms, definition echo [parameter echo], definition allocateString
      [parameter allocateString, (.word, .stringPrim .allocWord [eid allocateString.id 0])]]
    methods := [] }

private def initial (pointer : Core.Word := w 128) : Heap :=
  { cells := [{type := .bool, value := some (.bool true)}]
    evm := {memory := Evm.writeWord (fun _ => 0xa5) 64 pointer, memorySize := 96, returndata := [0xee]} }

private def run (result : Ty) (forms : List Form) (h : Heap := initial) :
    Option (Except Stop Value × Heap) :=
  let s := signature 0 "subject" [] result
  (applyFunction (program s forms) (inst s) [] []).outcome h

private def lit (bs : Bytes) : Form := (.string, .stringPrim (.literal bs) [])
private def prim (op : StringPrim) (args : List ExpressionId) : Form := (op.result, .stringPrim op args)
private def abc : Bytes := [0x61, 0x62, 0x63]

-- Both hashes have independent, fixed Keccak-256 vectors.
#guard match run (.product .string (.product .word (.product .word .word)))
    [lit [0x61], lit [0x62, 0x63], prim .concat [e 0, e 1], prim .length [e 2], prim .keccak [e 2],
     (.word, .literal (.hexadecimal "0x01")), prim .keccakWord [e 5],
     (.product .string (.product .word (.product .word .word)), .tuple [e 2, e 3, e 4, e 6])] with
  | some (.ok (.product (.string bs) (.product (.word n) (.product (.word k) (.word kw)))), _) =>
      bs == abc && n.val == 3 &&
        k.val == 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 &&
        kw.val == 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6
  | _ => false

-- Raw bytes include NUL and invalid UTF-8. Exercise both scalar comparison witnesses.
#guard match run (.product .bool .bool)
    [lit [0xff, 0], lit [0xff], lit [0], prim .concat [e 1, e 2],
     (.bool, .binary (e 0) .equal (e 3)), (.bool, .binary (e 0) .equal (e 1)),
     (.product .bool .bool, .tuple [e 4, e 5])] with
  | some (.ok (.product (.bool true) (.bool false)), _) => true
  | _ => false

-- The first pointer passes through the nominal memory<string> constructor and its field.
#guard match run (.product .word .word)
    [lit abc, prim .allocWord [e 0], (memoryString.resultType, .constructor memoryString [e 1]),
     (.word, .member (e 2) "ptr" 0), lit abc, prim .allocWord [e 4],
     (.product .word .word, .tuple [e 3, e 5])] with
  | some (.ok (.product (.word p) (.word q)), h) =>
      p.val == 128 && q.val == 192 && Evm.readWord h.evm.memory 64 == w 256 &&
        [128, 192].all (fun base => Evm.readWord h.evm.memory base == w 3 &&
          Evm.readBytes h.evm.memory (base + 32) 32 == abc.rightpad 32 0) && h.evm.memorySize == 256
  | _ => false

private def revertBody (bs : Bytes) := [lit bs, prim .revert [e 0]]

/-- A nullary body containing a literal and a primitive has exactly the primitive's
outcome. This lets the stateful tests compare the whole heap, including function fields. -/
private theorem run_unary_literal (op : StringPrim) (bs : Bytes) (h : Heap) :
    run op.result [lit bs, prim op [e 0]] h = (applyStringPrim op [.string bs]).outcome h := by
  let s := signature 0 "subject" [] op.result
  let forms := [lit bs, prim op [e 0]]
  let p := program s forms
  let body := functionBodyInstance p (definition s forms) (inst s)
  let root : StatementId := ⟨⟨id 0, 2⟩⟩
  have entry : functionInstance? p (inst s) = some body := by cases op <;> rfl
  have roots : statementRoots? body.source.roots = some [root] := rfl
  have inputs : body.source.inputs = [] := rfl
  have ret : body.source.lookupStatement? root =
      some ⟨root, Load.emptySpan, op.result, .returnStmt (some (e 1))⟩ := by cases op <;> rfl
  have litNode : body.source.lookupExpression? (e 0) =
      some {id := e 0, span := Load.emptySpan, type := .string, form := .stringPrim (.literal bs) []} := rfl
  have opNode : body.source.lookupExpression? (e 1) =
      some {id := e 1, span := Load.emptySpan, type := op.result, form := .stringPrim op [e 0]} := by
    cases op <;> rfl
  change (applyFunction p (inst s) [] []).outcome h = _
  rw [applyFunction_of_instance entry, invokeBody_of_facts (by rfl) roots
    (lexicalContext := body.context) (by rfl)]
  simp [inputs, allocateBinders, evalFunctionStatements_last ret, evalStatement_of_lookup ret,
    evalStatementForm_returnValue, evalExpression_of_lookup opNode, evalExpression_of_lookup litNode,
    evalForm_stringPrim, evalExpressions_cons, evalExpressions_nil, applyStringPrim_literal,
    ownedRequirements?, coercionRequirementIds, require_some, test_true, evalCoercions]

private theorem run_revert (bs : Bytes) (fits : bs.length < Core.wordModulus) (h : Heap) :
    run .unit (revertBody bs) h = some (.error (.fault (.halted (.revert bs))),
      {h with evm := Evm.StringMemory.revertState bs h.evm}) := by
  exact (run_unary_literal .revert bs h).trans (by rw [applyStringPrim_revert, ite_eq_left fits])

-- The entire halted heap for the former 33-byte refusal, from any initial heap.
example (h : Heap) :
    let bs : Bytes := List.replicate 33 0xff
    run .unit (revertBody bs) h = some (.error (.fault (.halted (.revert bs))),
      {h with evm := {h.evm with memory := Evm.writeBytes h.evm.memory 0 (bs ++ List.replicate 31 0)
                                 memorySize := Evm.expandedSize h.evm.memorySize 64}}) :=
  run_revert _ (by decide) h

example (bs : Bytes) (large : Core.wordModulus ≤ bs.length) (h : Heap) :
    run .unit (revertBody bs) h = some (.error (.refused (.failed "string primitive domain")), h) := by
  exact (run_unary_literal .revert bs h).trans (by rw [applyStringPrim_revert, ite_eq_right (Nat.not_lt_of_ge large)])

private def revertsWith (bs : Bytes) (extent : Nat) (wordAt64 : Core.Word) (h : Heap) : Bool :=
  match run .unit (revertBody bs) h with
  | some (.error (.fault (.halted (.revert data))), k) =>
      data == bs && Evm.readBytes k.evm.memory 0 extent == bs.rightpad extent 0 &&
        k.evm.memorySize == max h.evm.memorySize extent && k.evm.memory extent == h.evm.memory extent &&
        Evm.readWord k.evm.memory 64 == wordAt64 &&
        k.evm.returndata == h.evm.returndata && k.cells.length == h.cells.length
  | _ => false

#guard revertsWith [] 32 (w 128) {initial with evm := {initial.evm with memorySize := 0}}
#guard revertsWith abc 32 (w 128) initial
#guard revertsWith (List.range 32 |>.map UInt8.ofNat) 32 (w 128) initial
#guard revertsWith (List.replicate 33 0xff) 64 (w 128) initial
#guard revertsWith (List.range 64 |>.map UInt8.ofNat) 64 (w 128) initial
#guard revertsWith (List.replicate 65 0x41) 96 (w (0x41 * 256 ^ 31)) initial
#guard revertsWith (List.range 100 |>.map UInt8.ofNat) 128
  (Evm.wordOfBytes ((List.range 32).map fun i => UInt8.ofNat (64 + i))) initial

private def survey (s : ProgramFunctionSignature) (forms : List Form) : List Survey.Finding :=
  Survey.scanFunction (program s forms) (definition s forms)

#guard (survey (signature 0 "short" [] .unit) (revertBody abc)).isEmpty
#guard (survey (signature 0 "long" [] .unit) (revertBody (List.replicate 33 0xff))).isEmpty
#guard let s := signature 0 "revertLit" [⟨"s", .string, true⟩] .unit
  (survey s [parameter s, prim .revert [e 0]]).isEmpty

private def reference (s : ProgramFunctionSignature) : Form :=
  (s.scheme.body, .reference s.name (.declaration (inst s)))

-- The two calls bind their parameters in left-to-right order, preserving the caller's cell.
#guard match run .string
    [reference echo, lit [0xff], (.string, .call (e 0) [e 1] (.declaration (inst echo))),
     reference echo, lit [0, 0x80], (.string, .call (e 3) [e 4] (.indirect ⟨1, .string, .string, []⟩)),
     prim .concat [e 2, e 5]] with
  | some (.ok (.string bs), k) =>
      bs == [0xff, 0, 0x80] && (match k.cells.map Cell.value with
        | [some (.bool true), some (.string a), some (.string b)] => a == [0xff] && b == [0, 0x80]
        | _ => false)
  | _ => false

private def high := w (Core.wordModulus - 33)

private theorem high_allocation : Evm.StringMemory.allocWord abc (initial high).evm =
    .halt .invalid {(initial high).evm with
      memory := Evm.writeWord (initial high).evm.memory high.val (w 3), memorySize := Core.wordModulus} := by
  have load : Evm.mload (w 64) (initial high).evm = .next (some high) (initial high).evm := by
    simp [Evm.mload, Evm.withMemory, initial, show (w 64).val = 64 by decide,
      show 96 ≤ Core.wordModulus by decide]
  rw [Evm.StringMemory.allocWord, load]
  rfl

example (cells : List Cell) :
    let h := {initial high with cells}
    run .word [lit abc, prim .allocWord [e 0]] h = some (.error (.fault (.halted .invalid)),
      {h with evm := {h.evm with memory := Evm.writeWord h.evm.memory high.val (w 3)
                                 memorySize := Core.wordModulus}}) := by
  refine (run_unary_literal .allocWord abc {initial high with cells}).trans ?_
  simp only [applyStringPrim_allocWord, high_allocation]

private def allocateCall := [reference allocateString, lit abc,
  (.word, .call (e 0) [e 1] (.declaration (inst allocateString)))]

-- The allocation halts on its payload store. Its caller sees the callee's argument cell,
-- length header and expanded memory. This call is a faulting operand of keccakWord.
#guard match run .word (allocateCall ++ [prim .keccakWord [e 2]]) (initial high) with
  | some (.error (.fault (.halted .invalid)), k) =>
      Evm.readWord k.evm.memory high.val == w 3 && Evm.readWord k.evm.memory 64 == high &&
        k.evm.memorySize == Core.wordModulus && k.evm.memory (Core.wordModulus - 1) == 0xa5 &&
        k.evm.returndata == [0xee] && (match k.cells.map Cell.value with
          | [some (.bool true), some (.string arg)] => arg == abc
          | _ => false)
  | _ => false

-- Putting the same call in the unchosen arm leaves its header and parameter cell unallocated.
#guard match run .word (allocateCall ++ [(.bool, .reference "true" (.builtinBoolean true)),
    (.word, .literal (.hexadecimal "0x07")), (.word, .conditional (e 3) (e 4) (e 2))]) (initial high) with
  | some (.ok (.word v), k) => v == w 7 && k.cells.length == 1 && k.evm.memorySize == 96 &&
      k.evm.memory high.val == 0xa5
  | _ => false

end Solcore.Prove.Eval.Test.Strings
