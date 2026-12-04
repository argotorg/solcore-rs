import Solcore.Prove.Eval
import Solcore.Frontend.ProgramChecking
import Solcore.SourceSemantics.ProgramCheckingSoundness

/-!
# Test: the evaluator on a program checked by the frontend

A source text is checked by the frontend, the evaluator runs the expression that a function
returns, and `evaluate?` gives the run's value together with its derivation of
`ExpressionEvaluates`. The `#guard`s compare the value, and say which stop a function that
calls another one gets.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Frontend

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [{
    path := "main.solc"
    content := "pragma solcore;\n" ++ String.intercalate "\n" [
      "function chosen() returns ((word, word)) {",
      "  return 7 < 5 ? (1, 2) : (7 + 5, 0x01);",
      "}",
      "function caller() returns ((word, word)) { return chosen(); }"
    ]
  }]
  externalLibraries := []
}

/-- The program that the frontend checks, as the semantics has it. -/
def program? : Option SourceSemantics.Program :=
  match checkProgram workspace with
  | .ok checked => some (Program.ofChecked checked)
  | .error _ => none

/-- The expression of a body's `return`. -/
def returned? (source : TypedSource) : Option ExpressionId :=
  source.nodes.findSome? fun (node : Node) =>
    match node with
    | .statement statement =>
        match statement.form with
        | .returnStmt value => value
        | _ => none
    | .expression _ => none

/-- The frame of the body of the function of this name, which has no type parameter, and
the expression that it returns. -/
def subject? (name : String) : Option (Frame × ExpressionId) := do
  let program ← program?
  let signature ← program.signatures.functions.find? (fun signature => signature.name = name)
  let definition ← program.functions.find? (fun definition =>
    definition.body.owner = signature.id)
  let instantiation : DeclarationInstantiation := {
    declaration := signature.id
    parameterSubstitution := []
    type := signature.scheme.body
    predicates := []
    parameterComptime := signature.parameterComptime
    returnComptime := signature.returnComptime
  }
  let bodyInstance := functionBodyInstance program definition instantiation
  let id ← returned? bodyInstance.source
  pure (bodyFrame program bodyInstance [] [], id)

/-- A frame, an occurrence and an evaluation of it from the empty heap: the value comes with
the derivation that `evalExpression_evaluates` gives for the run. -/
def derivation? (name : String) :
    Option ((frame : Frame) × (id : ExpressionId) × Evaluation frame id ⟨[], default⟩) := do
  let (frame, id) ← subject? name
  let evaluation ← evaluate? frame id ⟨[], default⟩
  pure ⟨frame, id, evaluation⟩

/-- `7 < 5 ? (1, 2) : (7 + 5, 0x01)` evaluates to `(12, 1)`. -/
def chosenIsTwelveAndOne : Bool :=
  match derivation? "chosen" with
  | some ⟨_, _, evaluation⟩ =>
      match evaluation.value with
      | .product (.word left) (.word right) =>
          left == Core.Word.ofNatModulo 12 && right == Core.Word.ofNatModulo 1
      | _ => false
  | none => false

#guard chosenIsTwelveAndOne

/-- The stop of the expression that the function of this name returns, if its run stops. -/
def refusal? (name : String) : Option Refusal := do
  let (frame, id) ← subject? name
  match (evalExpression frame id).outcome ⟨[], default⟩ with
  | some (.error (.refused why), _) => some why
  | _ => none

#guard match refusal? "caller" with
  | some (.notCovered what) => what == "call"
  | _ => false

end Solcore.Prove.Eval.Test.Frontend
