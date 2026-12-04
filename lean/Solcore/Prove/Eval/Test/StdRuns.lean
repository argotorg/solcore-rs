import Solcore.Prove.Eval.Test.Loaded

/-! Calls of the executable loaded std. Each check specifies its dictionary, arguments and
observable result. The EVM return opcode is the source fault `.halted (.output bytes)`. -/

namespace Solcore.Prove.Eval.Test.StdRuns

open Lean (Json CoreM)
open Solcore.Frontend Solcore.Frontend.SourceInference Solcore.TypeSystem
open Solcore.SourceSemantics Solcore.SourceSemantics.Dynamic
open Solcore.Prove.Load
open Loaded

def word (n : Nat) : Value := .word (.ofNatModulo n)

def adt (lib : Library) (name : String) (types : List Ty := []) : CoreM Ty := do
  return Ty.nominal (← ofD (lib.catalog.dataType name)).id types

def ctor (lib : Library) (name : String) (types : List Ty) (fields : List Value) :
    CoreM Value := do
  let dataType ← ofD (lib.catalog.dataType name)
  let (_, inst) ← ofD (instantiateConstructor dataType 0 (.nominal dataType.id types))
  return .constructed inst fields

def inst (lib : Library) (name : String) (types : List Ty) : CoreM DeclarationInstantiation := do
  let sig ← ofD (lib.catalog.function name)
  let type := Solcore.TypeSystem.ParameterSubstitution.apply (sig.scheme.parameters.zip types) sig.scheme.body
  ofD (instantiateFunction sig type (some types))

def evidence (lib : Library) (json : Json) : CoreM TraitEvidence := do
  let (_, tree) ← ofD (readEvidence lib.catalog (fun _ => bad "open test type") #[] defaultFuel json)
  return traitEvidence tree

def impl (name : String) (types sub : List Json := []) : Json :=
  Json.mkObj [("impl", name), ("tyArgs", .arr types.toArray), ("sub", .arr sub.toArray)]

def call (ps : Programs) (name : String) (types : List Ty) (args : List Value)
    (dictionary : EvidenceEnvironment := []) : CoreM (EvalM Value) := do
  return applyFunction ps.std.program (← inst ps.library name types) dictionary args

/-- Select the actual declared-trait method using its closed implementation tree. -/
def methodCall (ps : Programs) (tree : TraitEvidence) (methodName : String)
    (args : List Value) : CoreM (EvalM Value) := do
  let .implementation goal (.declaration id) premises := tree | throwError "expected impl"
  let p := ps.std.program
  let some entry := methodEntry? p goal id methodName | throwError "missing method {methodName}"
  let some (body, dict) := selectEntry? p (Context.ofSignatures p.signatures) [] [] []
      goal tree (premises.map TraitEvidence.goal) entry | throwError "cannot select {methodName}"
  return invokeBody p body dict args

private def emptyHeap : Heap := ⟨[], {}⟩

private def check (label : String) (action : EvalM Value) (heap : Heap)
    (expected : Except Stop Value → Solcore.Evm.State → Bool) : CoreM Unit := do
  match action.outcome heap with
  | some (result, after) =>
      unless expected result after.evm do
        throwError "{label} returned {repr result} after allocating {after.cells.length} cells"
  | none => throwError "{label} has no outcome"

def checkRuns (ps : Programs) : CoreM Unit := do
  let lib := ps.library
  let p := ps.std.program
  let storage : Solcore.Evm.State := { storage := fun slot => .ofNatModulo (10 + slot.val) }
  check "clearStorageSlots" (← call ps "std:std.clearStorageSlots" [] [word 3, word 2])
    ⟨[], storage⟩ fun r s => match r with
      | .ok .unit => ([2, 3, 4, 5].map fun i => (s.storage (.ofNatModulo i)).val) == [12, 0, 0, 15]
      | _ => false
  let unitJ := Lean.Json.mkObj [("builtin", "unit")]
  let wordJ := Lean.Json.mkObj [("builtin", "word")]
  let sum ← adt lib sumName [.unit, .word]
  let size ← evidence lib (impl "std:StorageGeneric.impl#StorageSize<sum($0,$1)>" [unitJ, wordJ]
    [impl "std:std.impl#StorageSize<()>", impl "std:std.impl#StorageSize<word>"])
  check "StorageSize<sum((),word)>" (← methodCall ps size "size"
    [← ctor lib "std:std.Proxy" [sum] []]) emptyHeap fun r _ => match r with
      | .ok (.word v) => v.val == 2 | _ => false
  let errorType ← ofD (lib.catalog.dataType "std:std.Error")
  let (_, empty) ← ofD (instantiateConstructor errorType 1 (.nominal errorType.id []))
  check "revertWithError(Empty)" (← call ps "std:std.revertWithError" [] [.constructed empty []])
    emptyHeap fun r _ => match r with
      | .error (.fault (.halted (.revert []))) => true | _ => false
  let int8 ← ctor lib "std:signed.int8" [] [word 127]
  let td ← evidence lib (impl "std:signed.impl#Typedef<int8,word>")
  check "Typedef<int8,word>.rep" (← methodCall ps td "rep" [int8]) emptyHeap fun r _ =>
    match r with | .ok (.word v) => v.val == 127 | _ => false
  -- Builtin Int has no ProgramTraitSignature. Use its method definition and the body
  -- context specified by FromIntegerMethodSelected (this closed impl has no assumptions).
  let intImpl ← ofD (lib.catalog.implementation "std:signed.impl#Int<int8>")
  let some m := findMethod? intImpl "fromInteger" | throwError "missing fromInteger"
  let some d := findMethodDefinition? p m.id | throwError "missing fromInteger body"
  let body : BodyInstance := ⟨declarationContext p.signatures d.body.owner [] []
      d.body.solvedRequirements, d.body.source, d.body.resultType⟩
  check "Int<int8>.fromInteger" (invokeBody p body [] [.integer (-3)]) emptyHeap fun r _ =>
    match r, int8 with
    | .ok (.constructed i [.word v]), .constructed witness _ =>
        i == witness && v == Solcore.Core.Word.ofIntModulo (-3)
    | _, _ => false
  check "Int<int8>.fromInteger(128)" (invokeBody p body [] [.integer 128]) emptyHeap fun r _ =>
    match r with
    | .error (.fault (.halted (.revert bytes))) =>
        bytes == [0x4e, 0x48, 0x7b, 0x71] ++ Solcore.Evm.wordBytes (.ofNatModulo 0x11)
    | _ => false
  for a in [false, true] do
    for b in [false, true] do
      check "and" (← call ps "std:std.and" [] [.bool a, .bool b]) emptyHeap fun r _ =>
        match r with | .ok (.bool v) => v == (a && b) | _ => false
  let ord ← evidence lib (impl "std:std.impl#Ord<($0,$1)>" [wordJ, wordJ]
    [impl "std:std.impl#Ord<word>", impl "std:std.impl#Ord<word>"])
  for (a, b, c, d) in [(4, 3, 4, 2), (4, 2, 4, 2), (4, 1, 4, 2), (5, 0, 4, 9), (3, 9, 4, 0)] do
    check "Ord<pair>.gt" (← methodCall ps ord "gt"
      [.product (word a) (word b), .product (word c) (word d)]) emptyHeap fun r _ =>
        match r with | .ok (.bool v) => v == decide (a > c ∨ (a = c ∧ b > d)) | _ => false
  let boolJ := Lean.Json.mkObj [("builtin", "bool")]
  let reader := Lean.Json.mkObj [("adt", "std:std.CalldataWordReader"), ("args", .arr #[])]
  let callback ← inst lib "std:std.not" []
  let proxy ← ctor lib "std:std.Proxy" [.bool] []
  let trees ← [impl (invokableImplName 1) [boolJ, boolJ], impl "std:std.impl#ABIAttribs<bool>",
    impl "std:std.impl#ABIDecode<ABIDecoder(bool,$0),bool>" [reader]
      [impl "std:std.impl#WordReader<CalldataWordReader>"], impl "std:std.impl#ABIEncode<bool>"].mapM
        (evidence lib)
  let run ← call ps "std:dispatch.do_exec" [.bool, .bool, callback.type]
    [proxy, proxy, .global ⟨callback, []⟩] (trees.map fun t => (t.goal, t))
  for input in [false, true] do
    let abi : Solcore.Evm.State := {
      call := { calldata := List.replicate 35 0 ++ [if input then 1 else 0] }
      memory := Solcore.Evm.writeWord (fun _ => 0) 64 (.ofNatModulo 128)
      memorySize := 96 }
    check "do_exec(not)" run ⟨[], abi⟩ fun r _ => match r with
      | .error (.fault (.halted (.output bytes))) =>
          bytes == List.replicate 31 0 ++ [if input then 0 else 1]
      | _ => false
  let world : Solcore.Evm.State := {
    memorySize := 32
    memory := fun i => if i == 0 then 0xab else if i == 1 then 0xcd else 0
    outside := { callAt := fun cursor q =>
      if cursor == 0 && decide (q.kind = .call) && q.target.val == 9 && q.gas.val == 50000 &&
          q.child.call.calldata == [0xab, 0xcd] then .success [7, 8, 9] {} else .failure [] } }
  check "opcodes.call" (← call ps "std:opcodes.call" [] ([50000, 9, 0, 0, 2, 64, 3].map word))
    ⟨[], world⟩ fun r s => match r with
      | .ok (.word v) => v.val == 1 && s.outside.cursor == 1 && s.returndata == [7, 8, 9] &&
          [64, 65, 66].map s.memory == [7, 8, 9]
      | _ => false

#eval show CoreM Unit from do checkRuns (← programs)

end Solcore.Prove.Eval.Test.StdRuns
