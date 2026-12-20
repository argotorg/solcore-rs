import Solcore.Prove.Eval
import Solcore.Prove.Load.Test.Std
import Solcore.Evm.Yul.Decode

/-! The six std signatures are loaded. Their missing definitions follow the statement and
binder numbering of the SAIL reader. The fixture check compares each block with the decoder. -/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Assembly

open Frontend SourceInference SourceSemantics Dynamic
open Evm.Yul (Block Expr)

open Lean Elab Term in
/-- The catalog position of the function that std's document names `name`, read from the loaded
library so that no number is written here. -/
elab "stdPosition% " name:str : term => do
  let some std := (Load.libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.Std)
    | throwError "std is not loaded"
  let some (_, signature) := std.library.functions.find? (·.1 == name.getString)
    | throwErrorAt name "std has no function {name.getString}"
  return mkNatLit signature.id.declarationIndex

/-- The opcode wrappers used by the six laws. -/
inductive Wrapper where
  | add | sload | sstore | mstore | keccak256 | revert_
  deriving DecidableEq, Repr

namespace Wrapper

def all : List Wrapper := [.add, .sload, .sstore, .mstore, .keccak256, .revert_]

/-- Positions in std's catalog. The six equalities below check every field against the
loader's constants, which are emitted without executable code. -/
private def entry : Wrapper → Nat × String
  | .add => (stdPosition% "std:opcodes.add", "add")
  | .sload => (stdPosition% "std:opcodes.sload", "sload")
  | .sstore => (stdPosition% "std:opcodes.sstore", "sstore")
  | .mstore => (stdPosition% "std:opcodes.mstore", "mstore")
  | .keccak256 => (stdPosition% "std:opcodes.keccak256", "keccak256")
  | .revert_ => (stdPosition% "std:opcodes.revert_", "revert_")

def returnsWord : Wrapper → Bool
  | .add | .sload | .keccak256 => true
  | _ => false

def signature (f : Wrapper) : ProgramFunctionSignature :=
  let result := if f.returnsWord then TypeSystem.Ty.word else .unit
  { id := ⟨Load.libraryModule .standard "std" (by decide), f.entry.1⟩
    name := f.entry.2
    parameters := if f = .sload then [⟨"a", .word, false⟩]
      else [⟨"a", .word, false⟩, ⟨"b", .word, false⟩]
    returnTypes := [result], returnComptime := false, source := Load.emptyFunctionDecl
    scheme := {
      parameters := [], predicates := []
      body := .function (if f = .sload then .word else .product .word .word) result } }

example : Wrapper.add.signature = Sol.Std.opcodes.add.signature := rfl
example : Wrapper.sload.signature = Sol.Std.opcodes.sload.signature := rfl
example : Wrapper.sstore.signature = Sol.Std.opcodes.sstore.signature := rfl
example : Wrapper.mstore.signature = Sol.Std.opcodes.mstore.signature := rfl
example : Wrapper.keccak256.signature = Sol.Std.opcodes.keccak256.signature := rfl
example : Wrapper.revert_.signature = Sol.Std.opcodes.revert_.signature := rfl

def opcode : Wrapper → Evm.Opcode
  | .add => .add
  | .sload => .sload
  | .sstore => .sstore
  | .mstore => .mstore
  | .keccak256 => .keccak256
  | .revert_ => .revert

def localId (f : Wrapper) (i : Nat) : Resolved.LocalId := ⟨f.signature.id, i⟩

def binder (f : Wrapper) (i : Nat) (name : String) : TypedBinder :=
  { id := f.localId i, name, scheme := .mono .word }

def inputs (f : Wrapper) : List TypedBinder :=
  if f = .sload then [f.binder 0 "a"] else [f.binder 0 "a", f.binder 1 "b"]

def resultBinder (f : Wrapper) : TypedBinder := f.binder f.inputs.length "res"

def locals (f : Wrapper) : List Resolved.LocalId :=
  f.inputs.map (·.id) ++ (if f.returnsWord then [f.resultBinder.id] else [])

def block (f : Wrapper) : Block :=
  let args := if f = .sload then [.var (.source 0)] else [.var (.source 0), .var (.source 1)]
  let call := Expr.call (.opcode f.opcode) (.ofList args)
  .cons (if f.returnsWord then .assign [.source f.inputs.length] call else .expr call) .nil

def sid (f : Wrapper) (i : Nat) : StatementId := ⟨⟨f.signature.id, i⟩⟩
def resultId (f : Wrapper) : ExpressionId := ⟨⟨f.signature.id, 3⟩⟩

private def statement (f : Wrapper) (i : Nat) (form : StatementForm) : StatementNode :=
  ⟨f.sid i, Load.emptySpan, .unit, form⟩

def letNode (f : Wrapper) := f.statement 0 (.letDecl f.resultBinder none)
def assemblyNode (f : Wrapper) := f.statement (if f.returnsWord then 1 else 0)
  (.assembly f.locals f.block)
def returnNode (f : Wrapper) := f.statement 2 (.returnStmt (some f.resultId))
def resultNode (f : Wrapper) : ExpressionNode :=
  { id := f.resultId, span := Load.emptySpan, type := .word
    form := .reference "res" (.local f.resultBinder.id) }

def roots (f : Wrapper) : List StatementId :=
  if f.returnsWord then [f.sid 0, f.sid 1, f.sid 2] else [f.sid 0]

def source (f : Wrapper) : TypedSource :=
  { owner := f.signature.id, inputs := f.inputs, roots := f.roots.map .statement
    nodes := if f.returnsWord then [.statement f.letNode, .statement f.assemblyNode,
        .statement f.returnNode, .expression f.resultNode] else [.statement f.assemblyNode] }

def definition (f : Wrapper) : FunctionDefinition :=
  ⟨{ owner := f.signature.id, type := f.signature.scheme.body,
     resultType := if f.returnsWord then .word else .unit, solvedRequirements := [],
     source := f.source }⟩

def instantiation (f : Wrapper) : DeclarationInstantiation :=
  { declaration := f.signature.id, parameterSubstitution := [], predicates := [],
    type := f.signature.scheme.body, parameterComptime := f.signature.parameterComptime,
    returnComptime := false }

end Wrapper

/-- A catalog with the actual six signatures and just the six hand-built definitions. -/
def program : SourceSemantics.Program :=
  { signatures := {
      functions := Wrapper.all.map (·.signature), implRules := [], traits := []
      implementations := [], dataTypes := [], contracts := [] }
    functions := Wrapper.all.map (·.definition), methods := [] }

namespace Wrapper

def body (f : Wrapper) : BodyInstance := functionBodyInstance program f.definition f.instantiation

theorem instance_found (f : Wrapper) :
    functionInstance? program f.instantiation = some f.body := by cases f <;> rfl

theorem source_eq (f : Wrapper) : f.body.source = f.source := by cases f <;> rfl

def paramContext (f : Wrapper) : SourceSemantics.Context :=
  f.inputs.foldl (fun ctx b => ctx.withLocal b.id b.scheme) f.body.context

def resultContext (f : Wrapper) : SourceSemantics.Context :=
  f.paramContext.withLocal f.resultBinder.id f.resultBinder.scheme

theorem covers (f : Wrapper) : evidenceCovers f.body.context [] = true := by cases f <;> rfl
theorem roots_eq (f : Wrapper) : statementRoots? f.body.source.roots = some f.roots := by
  cases f <;> rfl
theorem params (f : Wrapper) : extendBinders? f.body.source.owner f.body.context
    f.body.source.inputs = some f.paramContext := by cases f <;> rfl

theorem let_extends (f : Wrapper) :
    extendBinder? f.source.owner f.paramContext f.resultBinder = some f.resultContext := by
  cases f <;> rfl

end Wrapper

/-- Read the blocks from the same SAIL document that supplied the signatures. -/
private def checkBlocks (text : String) : Except String Unit := do
  let functions ← (← (← Lean.Json.parse text).getObjVal? "functions").getArr?
  for f in Wrapper.all do
    let name := "std:opcodes." ++ f.signature.name
    let some fn := functions.find? (fun row => (row.getObjVal? "name").toOption == some (.str name))
      | throw s!"missing function {name}"
    let stmts ← (← fn.getObjVal? "body").getArr?
    let some asm := stmts.find? (fun row => (row.getObjVal? "k").toOption == some (.str "assembly"))
      | throw s!"missing assembly in {name}"
    let params ← (← fn.getObjVal? "params").getArr?
    let decoded ← Block.ofJson? params.size (← asm.getObjVal? "body")
    unless params.size = f.inputs.length ∧ decoded = f.block do
      throw s!"assembly differs in {name}"

run_cmd
  let directory := (System.FilePath.mk (← Lean.getFileName)).parent.getD "."
  let text ← IO.FS.readFile
    (directory / "../../../../../crates/driver/tests/fixtures/sail/std.sail.json")
  if let .error msg := checkBlocks text then throwError msg

/-- info: some 42 -/
#guard_msgs in
#eval do
  let (result, _) ← (applyFunction program Wrapper.add.instantiation []
    [.word (Core.Word.ofNatModulo 19), .word (Core.Word.ofNatModulo 23)]).outcome ⟨[], {}⟩
  let .ok (.word w) := result | none
  return w.val

/-- A taken iteration costs one fuel. The two source binders alias the same cell and
the third binder keeps its uninitialized cell. -/
private def once : Block :=
  .ofList [.for_ .nil (.lit (.word (Core.Word.ofNatModulo 1))) .nil (.ofList [.break_]),
    .assign [.source 0] (.lit (.word (Core.Word.ofNatModulo 10))),
    .assign [.source 1] (.lit (.word (Core.Word.ofNatModulo 20)))]

private def x := Wrapper.add.localId 0
private def y := Wrapper.add.localId 1
private def env : Dynamic.Environment := [(x, ⟨0⟩), (y, ⟨1⟩)]
private def start : Heap := ⟨[⟨.word, some (.word Core.Word.zero), none⟩, ⟨.word, none, none⟩], {}⟩

example : once.run 0 (assemblySource [some Core.Word.zero, some Core.Word.zero, none]) start.evm =
    .outOfFuel := rfl

#guard match (evalAssembly env [x, x, y] once).outcome start with
  | some (.ok (), ⟨[{ value := some (.word w), .. }, { value := none, .. }], _⟩) => w.val == 20
  | _ => false

/-- On halt the EVM write survives and the assignment to the source binder is discarded. -/
private def storeAndStop : Block :=
  let value := Expr.var (.source 0)
  .ofList [.assign [.source 0] (.lit (.word (Core.Word.ofNatModulo 41))),
    .expr (.call (.opcode .sstore) (.ofList [.lit (.word Core.Word.zero), value])),
    .expr (.call (.opcode .stop) .nil)]

#guard match (evalAssembly env [x] storeAndStop).outcome start with
  | some (.error (.fault (.halted .stop)), h) =>
    (h.evm.storage Core.Word.zero).val == 41 &&
    (match h.cells with | { value := some (.word w), .. } :: _ => w.val == 0 | _ => false)
  | _ => false

end Solcore.Prove.Eval.Test.Assembly
