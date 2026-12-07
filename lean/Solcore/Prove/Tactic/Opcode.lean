import Solcore.Prove.Tactic.Run
import Solcore.Evm.Yul.Equations

namespace Solcore.Prove.Tactic
open Frontend SourceInference SourceSemantics Dynamic Eval

/-- Run a source assembly statement at the supplied Yul fuel. On a completed block the
source locations are written back. A halt keeps the entering cells. -/
theorem assembly_atFuel (fuel : Nat) (frame : Frame) (locals : List Resolved.LocalId)
    (block : Evm.Yul.Block) (before : Heap) :
    (evalStatementForm frame (.assembly locals block)).outcome before =
      (let fallback := (do evalAssembly frame.environment locals block
                           pure (frame.context, .fallthrough frame.environment) : EvalM StatementResult).outcome before
       match assemblyLocals? frame.environment locals with
       | some locations =>
         match assemblyReads? before locations with
         | some words =>
           match block.run fuel (assemblySource words) before.evm with
           | .done source state =>
             match assemblyStores? source 0 { before with evm := state } locations with
             | some after => some (.ok (frame.context, .fallthrough frame.environment), after)
             | none => fallback
           | .halt reason state => some (.error (.fault (.halted reason)), { before with evm := state })
           | _ => fallback
         | none => fallback
       | none => fallback) := by
  dsimp only
  have fallback : (evalStatementForm frame (.assembly locals block)).outcome before =
      (do evalAssembly frame.environment locals block
          pure (frame.context, .fallthrough frame.environment) : EvalM StatementResult).outcome before := by
    rw [evalStatementForm, statementFormStep]
  cases locs : assemblyLocals? frame.environment locals with
  | none => exact fallback
  | some locations =>
    dsimp only
    cases reads : assemblyReads? before locations with
    | none => exact fallback
    | some words =>
      dsimp only
      cases run : block.run fuel (assemblySource words) before.evm with
      | done source state =>
        dsimp only
        cases stored : assemblyStores? source 0 { before with evm := state } locations with
        | none => exact fallback
        | some after =>
          rw [evalStatementForm_assembly_done frame locs reads run, assemblyAfter_eq reads stored]
      | halt _ _ => exact evalStatementForm_assembly_halt frame locs reads run
      | refused _ | outOfFuel => exact fallback

theorem write_append (cells fresh : List Cell) (s : Evm.State) (i : Nat) (v : Option Value) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨cells.length + i⟩ v =
      fresh[i]?.map (fun prev => ⟨cells ++ fresh.set i {prev with value := v}, s⟩) :=
  writeValue?_fresh ⟨cells, s⟩ fresh i v

private theorem write_append_zero (cells fresh : List Cell) (s : Evm.State) (v : Option Value) :
    writeValue? ⟨cells ++ fresh, s⟩ ⟨cells.length⟩ v =
      fresh[0]?.map (fun prev => ⟨cells ++ fresh.set 0 {prev with value := v}, s⟩) :=
  write_append cells fresh s 0 v

-- Dispatch only after the opcode and argument-list spine are known. Keep the symbolic
-- EVM operation visible so a caller can supply its transition.
open Lean Meta in
dsimproc [solcore_eval] opcodeDispatch (Evm.Opcode.run _ _ _) := fun e => do
  let_expr Evm.Opcode.run op args _ := e | return .continue
  unless (← isConstructorApp op) && (← getListLit? args).isSome do return .continue
  let some body ← unfoldDefinition? e (ignoreTransparency := true) | return .continue
  return .visit ((← reduceRecMatcher? body).getD body)

/-- Open one loaded wrapper and run its assembly blocks at the given fuel. Extra facts
can specify a symbolic opcode transition, including its resulting memory or revert. -/
syntax "solcore_opcode " Lean.Parser.Tactic.optConfig ident " at " term:arg
    (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| solcore_opcode $cfg:optConfig $name:ident at $n:term $[[$facts,*]]?) => do
    let extra := facts.map (·.getElems) |>.getD #[]
    `(tactic| solcore_run $cfg:optConfig $name [assembly_atFuel $n, assemblyLocals?, assemblyReads?, assemblyCellWord?,
      assemblyStores?, Resolved.LocalId.mk.injEq, List.mapM_cons, ↓Option.bind_eq_bind, ↓Option.pure_def,
      assemblySource, Evm.Yul.Frame.read, Evm.Yul.writeValues, Evm.Yul.Frame.writeMany,
      Evm.Yul.Frame.writeMany.go, Evm.Yul.Frame.write, Except.bind, Evm.update,
      write_append, write_append_zero, List.set, $extra,*])

end Solcore.Prove.Tactic
