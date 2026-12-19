import Solcore.Prove.Eval

/-!
# A match's arms, compiled

The evaluator selects a match arm by `selectCase?`, compiling each arm's pattern at the context
where it runs. At a prepared body that context is closed, so `solcore_prepare` compiles each arm
once (`patternCode`) and states `selectCase? = selectArms` over the compiled arms (`Arm`), whose
matching (`matchCode`) `simp` then runs on the scrutinee's value.
-/

namespace Solcore.Prove.Tactic

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- Precompute a pattern's instruction stream and its budget while its context is closed. -/
def patternCode (ctx : SourceSemantics.Context) (pat : TypedMatchPattern) :
    Option (Nat × List MatchPatternInstruction) := do
  let arity ← rootArity? ctx pat.source pat.resolution
  let code := matchPatternResolutionInstructions pat.resolution arity
  return (2 * code.length + 2, code)

/-- An already checked arm, retaining the evaluator's three possible matching outcomes. -/
abbrev Arm := (Nat × List MatchPatternInstruction) × List StatementId

def matchCode (ctx : SourceSemantics.Context) (v : Value) (code : Nat × List MatchPatternInstruction) :
    Option (Option (List (TypedBinder × Value))) :=
  match matchValues ctx code.1 [v] code.2 with
  | .matched bindings [] => some (some bindings)
  | .mismatch [] => some none
  | _ => none

def selectArms (ctx : SourceSemantics.Context) (v : Value) :
    List Arm → Option (List StatementId) → Option MatchCaseSelection
  | [], some body => some (.default body)
  | [], none => some .noBranch
  | (code, body) :: rest, fallback =>
    match matchCode ctx v code with
    | some (some bindings) => some (.arm body bindings)
    | some none => selectArms ctx v rest fallback
    | none => none

end Solcore.Prove.Tactic
