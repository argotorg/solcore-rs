import Solcore.Frontend.SourceInference.Expression

/-!
# Argument hints

A call's and a tuple's arguments are inferred through `argumentsWithHints`: on their own, or
against the types their hints give, from the state the hints give. The laws here carry a property
of the arm's state and the arguments' result through both ways, given the hints' frame
(`ArgumentHintsFrame`): the hints' start state differs from the arm's only in its type-variable
counter.
-/

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.Detail

open TypeSystem

/-- A tuple's elements as the tuple arm infers them: on their own, or against the tuple's hints. -/
abbrev tupleArguments (fuel : Nat) (context : Context) (expected : Option Ty)
    (sources : List Syntax.Expr) (state : State) :
    Except Error (List InferredExpression × State) :=
  argumentsWithHints (tupleElementHints expected sources.length state)
    (inferExprsFuel fuel context sources state)
    (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start)

/-- A call's arguments as the call arm infers them: on their own, or against the callee's
hints. -/
abbrev callArguments (fuel : Nat) (context : Context) (callee : Syntax.Expr)
    (sources : List Syntax.Expr) (state : State) :
    Except Error (List InferredExpression × State) :=
  argumentsWithHints (callArgumentHints context callee sources.length state)
    (inferExprsFuel fuel context sources state)
    (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start)

/-- A property of the arm's state and the arguments' result, which the arguments inferred on
their own have, which the hinted ones have from their start state, and which passes from a start
state to the arm's state whenever the two differ only in their type-variable counter, holds of
`argumentsWithHints`' result. The way hypotheses take a result's two parts, as the inference
sweeps' induction hypotheses do. -/
theorem argumentsWithHints_preserved {hinted : Option (List Ty × State)} {state : State}
    {arity : Nat} {plain : Except Error (List InferredExpression × State)}
    {infer : List Ty → State → Except Error (List InferredExpression × State)}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints hinted plain infer = .ok result)
    (frame : ∀ hints start, hinted = some (hints, start) →
      ArgumentHintsFrame state arity hints start)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      plain = .ok (arguments, final) → property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State), infer hints start = .ok (arguments, final) →
        property start (arguments, final)) : property state result := by
  rcases argumentsWithHints_cases success with found | ⟨hints, start, hintedEq, inferred, _⟩
  · exact plainProperty result.1 result.2 found
  · exact transport start (frame hints start hintedEq).start_eq result
      (hintedProperty hints start result.1 result.2 inferred)

/-- `argumentsWithHints_preserved` at a tuple's elements. -/
theorem tupleArguments_preserved {expected : Option Ty} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints (tupleElementHints expected sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
        .ok result)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      inferExprsFuel fuel context sources state = .ok (arguments, final) →
        property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State),
      inferConstructorArgumentsFuel fuel context sources hints start = .ok (arguments, final) →
        property start (arguments, final))
 :
    property state result :=
  argumentsWithHints_preserved success (fun _ _ hinted => tupleElementHints_frame hinted) transport
    plainProperty hintedProperty

/-- `argumentsWithHints_preserved` at a call's arguments. -/
theorem callArguments_preserved {callee : Syntax.Expr} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints (callArgumentHints context callee sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
        .ok result)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      inferExprsFuel fuel context sources state = .ok (arguments, final) →
        property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State),
      inferConstructorArgumentsFuel fuel context sources hints start = .ok (arguments, final) →
        property start (arguments, final))
 :
    property state result :=
  argumentsWithHints_preserved success (fun _ _ hinted => callArgumentHints_frame hinted) transport
    plainProperty hintedProperty

/-- `argumentsWithHints_preserved` for a property whose transport from the start state to the
arm's also takes the hints' counter bound. -/
theorem argumentsWithHints_preservedWithin {hinted : Option (List Ty × State)} {state : State}
    {arity : Nat} {plain : Except Error (List InferredExpression × State)}
    {infer : List Ty → State → Except Error (List InferredExpression × State)}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints hinted plain infer = .ok result)
    (frame : ∀ hints start, hinted = some (hints, start) →
      ArgumentHintsFrame state arity hints start)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      state.inference.next ≤ start.inference.next →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      plain = .ok (arguments, final) → property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State), infer hints start = .ok (arguments, final) →
        property start (arguments, final)) : property state result := by
  rcases argumentsWithHints_cases success with found | ⟨hints, start, hintedEq, inferred, _⟩
  · exact plainProperty result.1 result.2 found
  · have hintsFrame := frame hints start hintedEq
    exact transport start hintsFrame.start_eq hintsFrame.next_le result
      (hintedProperty hints start result.1 result.2 inferred)

/-- `argumentsWithHints_preservedWithin` at a tuple's elements. -/
theorem tupleArguments_preservedWithin {expected : Option Ty} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints (tupleElementHints expected sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
        .ok result)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      state.inference.next ≤ start.inference.next →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      inferExprsFuel fuel context sources state = .ok (arguments, final) →
        property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State),
      inferConstructorArgumentsFuel fuel context sources hints start = .ok (arguments, final) →
        property start (arguments, final)) :
    property state result :=
  argumentsWithHints_preservedWithin success (fun _ _ hinted => tupleElementHints_frame hinted)
    transport plainProperty hintedProperty

/-- `argumentsWithHints_preservedWithin` at a call's arguments. -/
theorem callArguments_preservedWithin {callee : Syntax.Expr} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State}
    {property : State → List InferredExpression × State → Prop}
    {result : List InferredExpression × State}
    (success : argumentsWithHints (callArgumentHints context callee sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
        .ok result)
    (transport : ∀ start, start =
        { state with inference := { state.inference with next := start.inference.next } } →
      state.inference.next ≤ start.inference.next →
      ∀ result, property start result → property state result)
    (plainProperty : ∀ (arguments : List InferredExpression) (final : State),
      inferExprsFuel fuel context sources state = .ok (arguments, final) →
        property state (arguments, final))
    (hintedProperty : ∀ (hints : List Ty) (start : State) (arguments : List InferredExpression)
      (final : State),
      inferConstructorArgumentsFuel fuel context sources hints start = .ok (arguments, final) →
        property start (arguments, final)) :
    property state result :=
  argumentsWithHints_preservedWithin success (fun _ _ hinted => callArgumentHints_frame hinted)
    transport plainProperty hintedProperty

/-- No call gives its arguments hints yet, so they are inferred on their own. The proofs that
take a call's arguments through this, and not through both ways, are the ones to generalize when
calls give hints. -/
theorem callArguments_plain {callee : Syntax.Expr} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State} :
    argumentsWithHints (callArgumentHints context callee sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
      inferExprsFuel fuel context sources state := by
  unfold callArgumentHints
  rfl

/-- No tuple gives its elements hints yet, so they are inferred on their own; as
`callArguments_plain`. -/
theorem tupleArguments_plain {expected : Option Ty} {fuel : Nat} {context : Context}
    {sources : List Syntax.Expr} {state : State} :
    argumentsWithHints (tupleElementHints expected sources.length state)
      (inferExprsFuel fuel context sources state)
      (fun hints start => inferConstructorArgumentsFuel fuel context sources hints start) =
      inferExprsFuel fuel context sources state := by
  unfold tupleElementHints
  rfl

/-- A field the hints' start state shares with the arm's: every one but the inference state. -/
theorem argumentHints_start_field {α : Type} {state start : State} (field : State → α)
    (shared : ∀ inference, field { state with inference } = field state)
    (startEq : start =
      { state with inference := { state.inference with next := start.inference.next } }) :
    field start = field state := by
  rw [startEq]
  exact shared _

end Solcore.Frontend.SourceInference.Detail
