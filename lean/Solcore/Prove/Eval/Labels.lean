import Solcore.Prove.Eval.Soundness
import Solcore.SourceSemantics.Dynamic.LiteralLabels

/-!
# Evaluating a literal label or a literal constant

`labelRun?` runs a label's or a literal's `fromInteger` as the admission premises
`LiteralLabelEvaluates` and `LiteralConstantEvaluates` state it: selected by `selectFromInteger?`
in `labelContext`, invoked from `labelHeap`, in the program it is given, which the callers make
`comptimeProgram` of the program. `labelChecks?` then tests that a pattern matches the value with
no binding and has no wildcard or binder; `constantChecks?` tests that the value is the literal's
constant. The loader runs them when it reads a label or a literal, and leaves the body out with
`LabelRun.failed`'s message. `labelChecks?_sound` and `constantChecks?_sound` are the premises
from runs that pass.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-- A label's run: the value its `fromInteger` returns, or why it has none. -/
inductive LabelRun where
  | value (value : Value) (after : Heap)
  | failed (reason : String)

/-- A fault in a label's message: a revert by its data in hexadecimal. -/
def labelFaultText : SemanticFault → String
  | .halted (.revert data) =>
      let digits := "0123456789abcdef".toList
      let hex := data.flatMap fun byte => [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!]
      s!"reverts with 0x{String.ofList hex}"
  | reason => s!"faults: {reprStr reason}"

/-- When a compile-time run reaches a statement replaced by `comptimeProgram`, report why the
Rust compiler does not evaluate it. Otherwise report the evaluator's refusal. -/
def comptimeRefusalText (why : Refusal) : String :=
  let text := match why with
    | .failed text | .notCovered text => text
  match text.splitOn comptimeRefusalPrefix with
  | _ :: rest :: _ => s!"its fromInteger is not evaluated at compile time: {(rest.splitOn "\"").headD rest}"
  | _ => s!"the evaluator does not run its fromInteger: {reprStr why}"

/-- Run a label's `fromInteger` at `type` on the integer `source` denotes, selected with the
label's `evidence`, from `labelHeap`, in `program`. -/
def labelRun? (program : SourceSemantics.Program) (owner : Resolved.DeclarationId)
    (type : TypeSystem.Ty) (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (evidence : PredicateEvidence) : LabelRun :=
  if literal.targetType ≠ type then .failed "its resolution is at another type" else
  if integerLiteralCarrier literal.targetType then
    .failed "its type is a builtin integer type" else
  match literalInteger? source literal.rawValue with
  | none => .failed "its spelling denotes no integer"
  | some integer =>
      match selectFromInteger? program (labelContext program owner literal evidence) []
          literal.requirement literal.targetType with
      | none => .failed "no fromInteger of its type is selected"
      | some (bodyInstance, calleeEvidence) =>
          match (invokeBody program bodyInstance calleeEvidence [.integer integer]).run.run
              labelHeap with
          | some (.ok value, after) => .value value after
          | some (.error (.fault reason), _) =>
              .failed s!"its fromInteger {labelFaultText reason}"
          | some (.error (.refused why), _) => .failed (comptimeRefusalText why)
          | none => .failed "its fromInteger does not return"

/-- A run that returns gives every premise of `LiteralLabelEvaluates` but the pattern's. -/
theorem labelRun?_sound {program : SourceSemantics.Program} {owner : Resolved.DeclarationId}
    {type : TypeSystem.Ty} {source : Syntax.CoreLiteralValue} {literal : IntegerLiteralResolution}
    {evidence : PredicateEvidence} {value : Value} {after : Heap}
    (ran : labelRun? program owner type source literal evidence = .value value after) :
    ∃ (integer : Int) (bodyInstance : BodyInstance) (calleeEvidence : EvidenceEnvironment),
      literal.targetType = type ∧
      SignedLiteralDenotes source literal.rawValue integer ∧
      ¬ literal.targetType.IntegerLiteralCarrier ∧
      FromIntegerMethodSelected program (labelContext program owner literal evidence) []
        literal.requirement literal.targetType bodyInstance calleeEvidence ∧
      BodyInvokes program bodyInstance calleeEvidence labelHeap [.integer integer] value after := by
  unfold labelRun? at ran
  split at ran
  · cases ran
  · next sameType =>
      split at ran
      · cases ran
      · next carrier =>
          split at ran
          · cases ran
          · next integer denotes =>
              split at ran
              · cases ran
              · next bodyInstance calleeEvidence selects =>
                  split at ran
                  · next value' after' returns =>
                      cases ran
                      exact ⟨integer, bodyInstance, calleeEvidence, Classical.not_not.mp sameType,
                        literalInteger?_sound denotes,
                        integerLiteralCarrier_sound (Bool.not_eq_true _ ▸ carrier),
                        selectFromInteger?_sound selects, invokeBody_invokes returns⟩
                  all_goals cases ran

/-- The label checks when its run returns a value that `pattern` matches in the body's context
with no binding, and `pattern` has no wildcard or binder. -/
def labelChecks? (program run : SourceSemantics.Program) (body : BodyDefinition)
    (type : TypeSystem.Ty) (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (evidence : PredicateEvidence) (pattern : List MatchPatternInstruction) : Option String :=
  match labelRun? run body.owner type source literal evidence with
  | .failed reason => some reason
  | .value value _ =>
      if pattern.all labelInstruction then
        match matchValues (definitionContext program body) (2 * pattern.length + 2) [value]
            pattern with
        | .matched [] [] => none
        | _ => some "its pattern does not match its value"
      else some "its pattern has a wildcard or a binder"

/-- A label that checks, with the evidence the loader read, in the program's compile-time
program, meets the admission premise. -/
theorem labelChecks?_sound {program : SourceSemantics.Program} {body : BodyDefinition}
    {type : TypeSystem.Ty} {source : Syntax.CoreLiteralValue} {literal : IntegerLiteralResolution}
    {evidence : PredicateEvidence} {pattern : List MatchPatternInstruction}
    (checks : labelChecks? program (comptimeProgram program) body type source literal evidence
      pattern = none) :
    LiteralLabelEvaluates program body type source literal pattern := by
  unfold labelChecks? at checks
  split at checks
  · cases checks
  · next value after ran =>
      split at checks
      · next closed =>
          split at checks
          · next matched =>
              obtain ⟨integer, bodyInstance, calleeEvidence, sameType, denotes, carrier, selects,
                invokes⟩ := labelRun?_sound ran
              have sound := matchValues_sound (context := definitionContext program body)
                (2 * pattern.length + 2) [value] pattern
              rw [matched] at sound
              obtain ⟨listMatches, _, _⟩ := sound
              generalize bindingsEq : ([] : List (TypedBinder × Value)) = bindings at listMatches
              cases listMatches with
              | cons head tail =>
                  cases tail
                  rename_i headBindings
                  obtain rfl : headBindings = [] := by simpa using bindingsEq.symm
                  exact ⟨integer, evidence, bodyInstance, calleeEvidence, value, after, sameType,
                    denotes, carrier, selects, invokes, head, closed⟩
          · cases checks
      · cases checks

/-! ## Constants -/

/-- A literal's constant, run as `labelRun?` in `run`: its `fromInteger`'s value as a constant,
or why it has none. A literal at an open type has none. -/
def constantRun? (run : SourceSemantics.Program) (owner : Resolved.DeclarationId)
    (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (evidence : PredicateEvidence) : Except String ConstantValue :=
  if !literal.targetType.freeVariables.isEmpty then .error "its type is not closed" else
  match labelRun? run owner literal.targetType source literal evidence with
  | .failed reason => .error reason
  | .value value _ =>
      match valueConstant? value with
      | some constant => .ok constant
      | none => .error "its fromInteger's value is no constant (it holds a closure, a location, a string or a mapping)"

/-- The literal checks when its run in `run` gives its constant. -/
def constantChecks? (run : SourceSemantics.Program) (body : BodyDefinition)
    (source : Syntax.CoreLiteralValue) (literal : IntegerLiteralResolution)
    (evidence : PredicateEvidence) (constant : ConstantValue) : Option String :=
  match constantRun? run body.owner source literal evidence with
  | .error reason => some reason
  | .ok found => if found = constant then none else some "its value is not its constant"

/-- A literal that checks, with the evidence the loader read, in the program's compile-time
program, meets the admission premise. -/
theorem constantChecks?_sound {program : SourceSemantics.Program} {body : BodyDefinition}
    {source : Syntax.CoreLiteralValue} {literal : IntegerLiteralResolution}
    {evidence : PredicateEvidence} {constant : ConstantValue}
    (checks : constantChecks? (comptimeProgram program) body source literal evidence constant =
      none) :
    LiteralConstantEvaluates program body source literal constant := by
  unfold constantChecks? at checks
  cases ran : constantRun? (comptimeProgram program) body.owner source literal evidence with
  | error reason => rw [ran] at checks; cases checks
  | ok found =>
      rw [ran] at checks
      have same : found = constant := by
        simp only at checks
        split at checks
        · next same => exact same
        · cases checks
      subst same
      unfold constantRun? at ran
      cases closed : literal.targetType.freeVariables.isEmpty
      · simp [closed] at ran
      · simp only [closed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
        cases returned : labelRun? (comptimeProgram program) body.owner literal.targetType source
            literal evidence with
        | failed reason => rw [returned] at ran; cases ran
        | value value after =>
            rw [returned] at ran
            simp only at ran
            cases constantFound : valueConstant? value with
            | none => rw [constantFound] at ran; cases ran
            | some found' =>
                rw [constantFound] at ran
                cases ran
                obtain ⟨integer, bodyInstance, calleeEvidence, _, denotes, carrier, selects,
                  invokes⟩ := labelRun?_sound returned
                have value_eq := valueConstant?_sound value _ constantFound
                exact ⟨integer, evidence, bodyInstance, calleeEvidence, after,
                  List.isEmpty_iff.mp closed, denotes, carrier, selects, value_eq ▸ invokes⟩

end Solcore.Prove.Eval
