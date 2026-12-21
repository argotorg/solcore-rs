import Solcore.SourceSemantics.ProgramCheckingSoundness
import Solcore.Prove.Load.PreludeDocument
import Solcore.Prove.Load.Lookup
import Solcore.Prove.Eval.Evaluator
import Solcore.Evm.Yul.Equations

/-! Compare source inference with the reader on the same assembly and local declarations. -/

set_option autoImplicit false

namespace Solcore.Test.Frontend.AssemblyLocals

open Lean Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics Dynamic
open Solcore.Prove.Load Solcore.Prove.Eval

private def native (text : String) (full := true) : Except String Program := do
  let loaded ← (Solcore.Frontend.loadProgram ⟨"main.sol", [⟨"main.sol", text⟩], []⟩).mapError reprStr
  let sigs ← (buildProgramSignatures loaded.environment).mapError reprStr
  let _ ← (validateProgramSignatureFormation sigs).mapError reprStr
  let check := if full then checkFullSourceFunctionBody else checkFunctionBody
  let functions ← sigs.functions.mapM fun f =>
    (check loaded.environment sigs f).mapError fun err => s!"{f.name}: {reprStr err}"
  return Program.ofChecked ⟨loaded.environment, sigs, functions, []⟩

private def own (lib : Library) : Program :=
  ⟨lib.ownSignatures, lib.definitions.toList.map Prod.snd, lib.methods.toList.map Prod.snd⟩

private def reader (text : String) : Except String Program := do
  let base ← readPrelude.mapError reprStr
  let lib ← (readLibrary (some base) (← Json.parse text)).mapError reprStr
  unless lib.leftOut.isEmpty do throw "reader left out a fixture body"
  return (own base).extend (own lib)

private def tyName (p : Program) (type : TypeSystem.Ty) : String :=
  match type with
  | .constructor (.declaration id) => ((p.signatures.dataType? id).map (·.name)).getD "?"
  | .application h a => tyName p h ++ "<" ++ tyName p a ++ ">"
  | t => reprStr t

private def ctorName (p : Program) (k : DataConstructorInstantiation) : String :=
  s!"{tyName p k.resultType}#{k.constructor.constructorIndex}"

private def binders (body : TypedSource) : List TypedBinder := body.inputs ++ body.nodes.flatMap fun
  | .statement ⟨_, _, _, .letDecl b _⟩ => [b]
  | .statement ⟨_, _, _, .matchWith m⟩ => m.cases.flatMap fun arm =>
      arm.pattern.coverageRow.filterMap fun | .binder b => some b | _ => none
  | _ => []

/-- Follow the actual occurrence edges. For this corpus each source binding has a unique
name, so it can identify its declaration across the producers' private local numbering. -/
private def structureOf (p : Program) (src : TypedSource) : Except String (List String) := do
  let bs := binders src
  unless (bs.map (·.name)).Nodup do throw "fixture requires distinct source binder names"
  let binder := fun (id : Resolved.LocalId) => (bs.find? (·.id == id)).map (·.name) |>.getD "?"
  let shape := fun (n : Node) => do
    let (type, label) ← match n with
      | .expression e => do
        unless e.coercions.isEmpty && e.requirements.isEmpty do throw "unexpected evidence"
        let label ← match e.form with
          | .reference _ (.local id) => pure ("ref " ++ binder id)
          | .reference _ (.builtinBoolean b) => pure s!"bool {b}"
          | .constructor k _ => pure ("ctor " ++ ctorName p k)
          | _ => throw "unexpected expression"
        pure (e.type, label)
      | .statement s => do
        let label ← match s.form with
          | .letDecl b init => pure s!"let {b.name} {tyName p b.scheme.body} {init.isSome}"
          | .assignValue a .equal _ =>
            unless a.target.projections.isEmpty && a.requirements.isEmpty do throw "unexpected place"
            pure ("assign " ++ binder a.target.root)
          | .matchWith m =>
            let rows ← m.cases.mapM fun arm => arm.pattern.coverageRow.mapM fun
              | .constructor k n => pure s!"{ctorName p k}/{n}"
              | .binder b => pure s!"bind {b.name} {tyName p b.scheme.body}"
              | _ => throw "unexpected pattern"
            pure s!"match {rows} {m.defaultBody.isSome}"
          | .assembly ids block => pure s!"assembly {ids.map binder} {reprStr block}"
          | .returnStmt _ => pure "return"
          | .block _ => pure "block"
          | _ => throw "unexpected statement"
        pure (s.type, label)
    match n with
    | .statement st =>
      -- A native return retains its result type. The reader gives statements unit.
      if type != .unit then
        let .returnStmt (some id) := st.form | throw s!"unexpected statement type at {label}"
        unless (src.lookupExpression? id).map (·.type) == some type do throw "wrong return type"
      return label
    | .expression _ => return label ++ " " ++ tyName p type
  let rec walk : Nat → NodeId → Except String (List String)
    | 0, _ => throw "cyclic fixture body"
    | depth + 1, id => do
      let some n := src.lookupNodeId? id | throw "missing occurrence"
      let children ← n.references.mapM (walk depth)
      return (← shape n) :: children.flatten ++ [")"]
  let inputs := src.inputs.map fun b => s!"param {b.name} {tyName p b.scheme.body} {b.comptime}"
  return inputs ++ (← src.roots.mapM (walk (src.nodes.length + 1))).flatten

private def resultLabel (p : Program) : Except Stop Value → String
  | .ok (.word w) => s!"word {w.val}"
  | .ok (.constructed k []) => ctorName p k
  | .error (.fault (.halted .stop)) => "stop"
  | .error (.fault (.halted (.revert data))) => s!"revert {data}"
  | .error (.refused (.notCovered why)) => why
  | .error (.refused (.failed why)) => why
  | other => reprStr other

private def w := Core.Word.ofNatModulo

private def gapBlock : Evm.Yul.Block := .ofList [
  .assign [.source 1] (.call (.opcode .add) (.ofList [.var (.source 0), .lit (.word (w 1))])),
  .expr (.call (.opcode .sstore) (.ofList [.lit (.word (w 0)), .var (.source 1)]))]

private def haltBlock : Evm.Yul.Block := .ofList [
  .expr (.call (.opcode .mstore) (.ofList [.lit (.word (w 0)), .var (.source 0)])),
  .expr (.call (.opcode .revert) (.ofList [.lit (.word (w 0)), .lit (.word (w 32))]))]

-- These are the two state-changing blocks extracted below. Their equations retain
-- the whole EVM state, including its function-valued fields, for any starting state.
example (a : Core.Word) (s : Evm.State) :
    gapBlock.run 0 (assemblySource [some a, none]) s =
      .done (Evm.update (assemblySource [some a, none]) 1 (some (a.add (w 1))))
        (Evm.sstore (w 0) (a.add (w 1)) s) := rfl

example (a : Core.Word) (s : Evm.State) :
    let after := {s with memory := Evm.writeWord s.memory 0 a, memorySize := Evm.expandedSize s.memorySize 32}
    haltBlock.run 0 (assemblySource [some a]) s = .halt (.revert (Evm.wordBytes a)) after := by
  let after := {s with memory := Evm.writeWord s.memory 0 a, memorySize := Evm.expandedSize s.memorySize 32}
  have store : Evm.mstore (w 0) a s = .next none after := rfl
  have bytes : Evm.readBytes after.memory 0 32 = Evm.wordBytes a := by
    simpa only [after, Evm.writeWord, Evm.wordBytes_length] using Evm.readBytes_writeBytes s.memory 0 (Evm.wordBytes a)
  have halt : Evm.revert (w 0) (w 32) after = .halt (.revert (Evm.wordBytes a)) after := by
    have size : Evm.expandedSize after.memorySize 32 = after.memorySize := by
      simp [after, Evm.expandedSize, Nat.max_assoc]
    simp only [Evm.revert, Evm.withMemory, show (w 0).val = 0 by decide,
      show (w 32).val = 32 by decide, Nat.zero_add, show 32 ≤ Core.wordModulus by decide,
      ite_true, reduceCtorEq, size, bytes, ite_false]
  simp [haltBlock, Evm.Yul.Block.ofList, Evm.Yul.Args.ofList, Evm.Yul.Frame.read, assemblySource, store, halt]
  rfl

private def inspect (p : Program) (name expected : String) :
    Except String (List String) := do
  let before : Evm.State := {memory := fun _ => 0xa5, storage := fun _ => w 99, returndata := [0xee]}
  let some f := p.signatures.functions.find? (·.name == name) | throw s!"missing {name}"
  let some body := p.functions.find? (·.body.owner == f.id) | throw s!"missing body {name}"
  let inst ← (instantiateFunction f f.scheme.body (some [])).mapError reprStr
  let args := f.parameters.map fun b => if b.type == .bool then Value.bool false else .word (w 5)
  let some (result, heap) := (applyFunction p inst [] args).outcome ⟨[], before⟩ | throw s!"no outcome for {name}"
  let actual := resultLabel p result
  unless actual == expected do throw s!"{name} gave {actual}, expected {expected}"
  let bytes := if name == "halted" then Evm.wordBytes (w 5) else List.replicate 32 0xa5
  let s := heap.evm
  unless Evm.readBytes s.memory 0 32 == bytes && s.memory 32 == 0xa5 &&
      s.memorySize == (if name == "halted" then 32 else 0) && s.returndata == [0xee] &&
      s.storage (w 0) == (if name == "gap" then w 6 else w 99) && s.storage (w 1) == w 99 do
    throw s!"{name} has the wrong EVM effect"
  let blocks := body.body.source.nodes.filterMap fun
    | .statement ⟨_, _, _, .assembly ids block⟩ => some (ids.map (·.binderIndex), block)
    | _ => none
  match name with
  | "gap" => unless blocks == [([0, 3], gapBlock)] do throw "wrong sparse storage block"
  | "halted" => unless blocks == [([0], haltBlock)] do throw "wrong memory/revert block"
  | "lateWord" => unless blocks.map Prod.fst == [[0, 1, 2]] do throw "missing late word prefix"
  | "lateBool" => unless blocks.map Prod.fst == [[0, 2]] do throw "late bool in word prefix"
  | _ => pure ()
  structureOf p body.body.source

private def compare (a c : Program) (name expected : String) : Except String Unit := do
  let first ← inspect a name expected
  let second ← inspect c name expected
  unless first == second do throw s!"{name} body mismatch\n{first}\n{second}"

private def positive : Except String Unit := do
  let src := include_str "AssemblyLocals/fixtures/main.sol"
  let a ← native src
  let c ← reader (include_str "AssemblyLocals/fixtures/main.sail.json")
  let tag := "Tag<" ++ reprStr TypeSystem.Ty.word ++ ">#0"
  for (n,r) in [("opcode","word 10"), ("matched","word 5"), ("singleton",tag), ("inferredProxy",tag),
      ("stopWord","stop"), ("lateWord","word 5"), ("lateBool","word 5"), ("shadow","word 12"),
      ("gap","word 6"), ("halted", s!"revert {Evm.wordBytes (w 5)}"),
      ("unread","local without a value"),
      ("unreadAsm","Yul: Solcore.Evm.Yul.Reason.unknownVar (Solcore.Evm.Yul.Var.source 0)")] do
    compare a c n r
  let arm ← native (include_str "AssemblyLocals/fixtures/armCapture/main.sol")
  let armDoc ← reader (include_str "AssemblyLocals/fixtures/armCapture/main.sail.json")
  compare arm armDoc "captured" "word 5"
  let flow ← native (include_str "AssemblyLocals/fixtures/control/main.sol")
  let flowDoc ← reader (include_str "AssemblyLocals/fixtures/control/main.sail.json")
  compare flow flowDoc "control" "word 13"
  if (native src false).isOk then throw "compiler profile unexpectedly accepted a bare local"
  if (native "pragma solcore; function f() { assembly { stop() } }" false).isOk then
    throw "compiler profile unexpectedly accepted an assembly block"

private def refuses (src why : String) : Except String Unit := do
  match native src with
  | .ok _ => throw "expected a source diagnostic"
  | .error err => unless err.contains why do throw s!"expected {why}, got {err}"

private def negative : Except String Unit := do
  refuses (include_str "AssemblyLocals/fixtures/nonWord/main.sol") "SC0204"
  refuses (include_str "AssemblyLocals/fixtures/outOfScope/main.sol") "SC0211"
  refuses (include_str "AssemblyLocals/fixtures/functionCapture/main.sol") "SC0211"
  refuses (include_str "AssemblyLocals/fixtures/reserved/main.sol") "SC0245"
  refuses (include_str "AssemblyLocals/fixtures/unknownWrite/main.sol") "SC0211"
  let p ← reader (include_str "AssemblyLocals/fixtures/unknownWrite/main.sail.json")
  discard <| inspect p "unknownWrite" "Yul: Solcore.Evm.Yul.Reason.unknownVar (Solcore.Evm.Yul.Var.yul \"unknown\")"

  let checkPair := fun src doc reason => do
    compare (← native src) (← reader doc) "f" reason
  checkPair (include_str "AssemblyLocals/fixtures/inner/main.sol")
    (include_str "AssemblyLocals/fixtures/inner/main.sail.json")
    "Yul: Solcore.Evm.Yul.Reason.duplicate (Solcore.Evm.Yul.Var.yul \"x\")"
  checkPair (include_str "AssemblyLocals/fixtures/tailWord/main.sol")
    (include_str "AssemblyLocals/fixtures/tailWord/main.sail.json")
    "Yul: Solcore.Evm.Yul.Reason.arity \"expression statement\" 0 1"
  refuses (include_str "AssemblyLocals/fixtures/datacopy/main.sol") "unavailable Yul operation datacopy"
  refuses (include_str "AssemblyLocals/fixtures/unused/main.sol") "unknown type of uninitialized local x"
  for doc in [(include_str "AssemblyLocals/fixtures/datacopy/main.sail.json"),
              (include_str "AssemblyLocals/fixtures/unused/main.sail.json")] do
    if (reader doc).isOk then throw "unexpected reader body"

#eval IO.ofExcept positive
#eval IO.ofExcept negative

end Solcore.Test.Frontend.AssemblyLocals
