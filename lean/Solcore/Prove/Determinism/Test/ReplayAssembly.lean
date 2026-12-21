import Solcore.Prove.Determinism.Test.ReplayHeap
import Solcore.Evm.Yul.Equations

/-! A bounded Yul witness for the concrete replay. A checked table can share the
digest of a storage mapping key across the reads and writes of a contract. -/
namespace Solcore.Prove.Determinism.Test.Replay
open Frontend SourceSemantics SourceSemantics.Dynamic Eval
open Core Evm Evm.Yul

structure HashRow where
  bytes : Evm.Bytes
  digest : Word
  checked : hashBytes bytes = digest

private def cached (bytes : Evm.Bytes) : List HashRow → Word
  | [] => hashBytes bytes
  | r :: rs => if bytes = r.bytes then r.digest else cached bytes rs

private theorem cached_eq (bytes : Evm.Bytes) (rs : List HashRow) : cached bytes rs = hashBytes bytes := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [cached]
    split <;> first | subst bytes; exact r.checked.symm | exact ih

private def hashBlock : Yul.Block := .cons (.assign [.source 2] (.call (.opcode .keccak256)
  (.cons (.var (.source 0)) (.cons (.var (.source 1)) .nil)))) .nil

private def runBlock (rows : List HashRow) (n : Nat) (b : Yul.Block) (src : Yul.Source) (s : Evm.State) : Yul.Outcome :=
  if b = hashBlock then
    match src 0, src 1 with
    | some o, some size =>
      match withMemory o.val size.val s (fun t => .next (some (cached (readBytes t.memory o.val size.val) rows)) t) with
      | .next (some w) t => .done (update src 2 (some w)) t
      | _ => b.run n src s
    | _, _ => b.run n src s
  else b.run n src s

private theorem runBlock_eq (rows n b src s) : runBlock rows n b src s = b.run n src s := by
  unfold runBlock
  split
  · subst b
    split <;> try rfl
    next o len ho hlen =>
      simp only [cached_eq]
      split <;> try rfl
      next w t op =>
        change keccak256 o len s = .next (some w) t at op
        simp [hashBlock, Yul.Frame.read, ho, hlen, op, writeValues, Yul.Frame.writeMany, Yul.Frame.writeMany.go,
          Yul.Frame.write, Except.bind]
  · rfl

def assembly (rows : List HashRow) (fuel : Nat) (env : Dynamic.Environment) (locals : List Resolved.LocalId)
    (block : Yul.Block) : EvalM Unit := fun h => do
  let ls ← assemblyLocals? env locals
  let words ← assemblyReads? h ls
  match runBlock rows fuel block (assemblySource words) h.evm with
  | .done source state =>
    let k ← assemblyStores? source 0 { h with evm := state } ls
    return (.ok (), k)
  | .halt halt state => return (.error (.fault (.halted halt)), { h with evm := state })
  | _ => none

theorem assembly_sim (pad : List Cell) (rows n e ls b) :
    Prefix.Sim pad id (assembly rows n e ls b) (evalAssembly (Prefix.env pad.length e) ls b) := by
  intro h r k out
  simp only [EvalM.outcome, ExceptT.run, StateT.run, assembly, runBlock_eq, Option.bind_eq_bind] at out
  obtain ⟨locs, locEq, rest⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨words, readEq, rest⟩ := Option.bind_eq_some_iff.mp rest
  have locs' := (Prefix.localList pad e ls).trans (congrArg (Option.map (List.map (Prefix.loc pad.length))) locEq)
  have reads' := (Prefix.reads pad h locs).trans readEq
  cases run : b.run n (assemblySource words) h.evm with
  | outOfFuel | refused => rw [run] at rest; cases rest
  | halt halt s =>
    rw [run] at rest; cases rest
    exact evalAssembly_halt locs' reads' run
  | done src s =>
    rw [run] at rest
    obtain ⟨next, stored, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have writes := (Prefix.stores pad {h with evm := s} locs src 0).trans (congrArg (Option.map (Prefix.heap pad)) stored)
    have done := evalAssembly_done locs' reads' run
    rw [assemblyAfter_eq reads' writes] at done
    exact done

end Solcore.Prove.Determinism.Test.Replay
