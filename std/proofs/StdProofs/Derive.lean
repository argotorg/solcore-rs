import StdProofs.Values

/-! Preparing and registering a law in one command at a user's instantiation. Ported from
solcore-lean's `Std/Laws/Derive.lean`; both commands take std as the default base. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence nominalWord storageRef)

/-- Describe a call with argument values, an outcome and a state transformer. The command prepares the
loaded body and proves the stated result from the registered callee laws. -/
syntax "solcore_derive " ident " as " ident (" in " ident)? (" at " term)? (" with " term)?
  " | " (ppSpace bracketedBinder)* " => " term " yields " term " leaving " term : command

elab_rules : command
  | `(solcore_derive $fn:ident as $name:ident $[in $base]? $[at $types]? $[with $dict]?
       | $binders:bracketedBinder* => $args yields $result leaving $state) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    elabCommand (← `(solcore_prepare $fn as $name in $base $[at $types]? $[with $dict]?))
    let entry := (← getCurrNamespace) ++ name.getId
    let some info := (Tactic.prepared.getState (← getEnv)).find? entry | throwErrorAt fn "expected a loaded body"
    let body := mkIdent (entry ++ `body)
    let evidence := mkIdent (entry ++ `evidence)
    let inst := mkIdent (entry ++ `instantiation)
    let law := mkIdentFrom name (name.getId ++ `law)
    let call ← if info.function then `(fun p => applyFunction p $inst $evidence)
                else `(fun p => invokeBody p ($body p) $evidence)
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
      $binders:bracketedBinder* (h : Heap) : CallOutcome ($call p $args) h $result ($state h.evm) := by
        dsimp only
        solcore_run $name:ident))

/-- The one-word representation of a nominal wrapper. The impl can have type parameters.
Use its checked evidence and value encoder together when selecting a mapping dictionary. -/
syntax "solcore_word_rep " ident " as " ident (" in " ident)? (" at " term)?
    " using " term : command

elab_rules : command
  | `(solcore_word_rep $impl:ident as $name:ident $[in $base]? $[at $types]? using $encoder) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let types ← match types with | some ts => pure ts | none => `([])
    let sig := mkIdent (impl.getId ++ `signature)
    let fn := mkIdent (impl.getId ++ `rep.definition)
    let member := mkIdentFrom name (name.getId ++ `member)
    let encode := mkIdentFrom name (name.getId ++ `encode)
    let body := mkIdent (name.getId ++ `body)
    let law := mkIdentFrom name (name.getId ++ `law)
    elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $sig $types []))
    elabCommand (← `(solcore_data $encode : Word → Value := $encoder))
    elabCommand (← `(solcore_prepare $fn as $name in $base at $types))
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (w : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [$encode w]) h (.ok (.word w)) h.evm := by
      solcore_run $name:ident [$encode:term, storageRef, nominalWord]))

end Solcore.Prove.StdLaws
