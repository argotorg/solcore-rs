import Solcore.Syntax.Parser.Internal.ParameterSoundness
import Solcore.Syntax.Parser.Internal.DelimitedTotality
import Solcore.Syntax.Parser.Terms
import Solcore.Syntax.Parser.Internal.Basics
import Solcore.Syntax.Validity
import Solcore.Syntax.Parser.Internal.TypeTotality
import Solcore.Syntax.Parser.Internal.DelimitedSoundness
import Solcore.Syntax.Internal.ExpressionOutcomes

/-!
Proofs about the parsers of expression atoms: token-window and cursor laws, source
validity, soundness against the declarative grammar, and exact outcomes.
-/

section
-- leanmerge: from Solcore.Syntax.Parser.LiteralTotalityProperties
/-! Totality contracts for canonical literal token consumers. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

/-- Core-literal recognition has no internal-failure path. -/
theorem coreLiteral_ordinary : Parser.Ordinary coreLiteral := by
  intro input
  cases result : coreLiteral input with
  | ok literal next => exact Or.inl ⟨literal, next, rfl⟩
  | reject failure next => exact Or.inr ⟨failure, next, rfl⟩
  | invariant error =>
      unfold coreLiteral at result
      cases found : input.peek? with
      | none => simp [found, rejectAt] at result
      | some token =>
          rcases token with ⟨span, kind⟩
          cases kind <;> simp [found, rejectAt] at result

theorem coreLiteral_ne_invariant (input : State)
    (error : ParserInvariantError) :
    coreLiteral input ≠ .invariant error :=
  coreLiteral_ordinary.ne_invariant input error

/-- Boolean builtin recognition has no internal-failure path. -/
theorem booleanIdentifier_ordinary : Parser.Ordinary booleanIdentifier := by
  intro input
  cases result : booleanIdentifier input with
  | ok name next => exact Or.inl ⟨name, next, rfl⟩
  | reject failure next => exact Or.inr ⟨failure, next, rfl⟩
  | invariant error =>
      unfold booleanIdentifier at result
      cases found : input.peek? with
      | none => simp [found, rejectAt] at result
      | some token =>
          rcases token with ⟨span, kind⟩
          cases kind <;> simp [found, rejectAt] at result
          case keyword keyword =>
            cases keyword <;> simp only at result <;> cases result

theorem booleanIdentifier_ne_invariant (input : State)
    (error : ParserInvariantError) :
    booleanIdentifier input ≠ .invariant error :=
  booleanIdentifier_ordinary.ne_invariant input error

/-- Core literals can serve as strict elements of generic parser loops. -/
theorem coreLiteral_elementTotalityContract :
    ElementTotalityContract coreLiteral := {
  validFor := coreLiteral_validFor.mono (fun _ _ _ => trivial)
  preservesTokenWindow := coreLiteral_preservesTokenWindow
  cursorLtOnSuccess := coreLiteral_cursor_lt_onSuccess
  invariantFree := fun input _ error =>
    coreLiteral_ne_invariant input error
}

/-- Boolean builtins can serve as strict elements of generic parser loops. -/
theorem booleanIdentifier_elementTotalityContract :
    ElementTotalityContract booleanIdentifier := {
  validFor := booleanIdentifier_validFor.mono (fun _ _ _ => trivial)
  preservesTokenWindow := booleanIdentifier_preservesTokenWindow
  cursorLtOnSuccess := booleanIdentifier_cursor_lt_onSuccess
  invariantFree := fun input _ error =>
    booleanIdentifier_ne_invariant input error
}

end Solcore.Syntax.Parser
end

section
-- leanmerge: from Solcore.Syntax.Parser.Expression.Atom
/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomProperties`
-/

set_option autoImplicit false

/-! Provenance and state contracts for canonical Core expression atoms. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

namespace ExpressionAtomInternals

private theorem advance?_state_shape {input next : State} {token : Token}
    (advanced : input.advance? = some (token, next)) :
    input.peek? = some token ∧
      next = { input with cursor := input.cursor + 1 } := by
  unfold State.advance? at advanced
  cases found : input.peek? with
  | none => simp [found] at advanced
  | some current =>
      simp only [found, Option.map_some] at advanced
      cases advanced
      exact ⟨rfl, rfl⟩

private theorem atomBind_ok_components {alpha beta : Type}
    {first : Parser alpha} {next : alpha → Parser beta}
    {input final : State} {value : beta}
    (parsed : (first >>= next) input = .ok value final) :
    ∃ firstValue afterFirst,
      first input = .ok firstValue afterFirst ∧
        next firstValue afterFirst = .ok value final := by
  change (match first input with
    | .ok firstValue afterFirst => next firstValue afterFirst
    | .reject failure rejected => .reject failure rejected
    | .invariant error => .invariant error) = .ok value final at parsed
  cases firstResult : first input with
  | ok firstValue afterFirst =>
      rw [firstResult] at parsed
      exact ⟨firstValue, afterFirst, rfl, parsed⟩
  | reject failure rejected => rw [firstResult] at parsed; contradiction
  | invariant error => rw [firstResult] at parsed; contradiction

/-- Expression names retain the ordinary or Boolean builtin token range. -/
theorem expressionName_validFor :
    expressionName.ValidFor Located.ValidFor := by
  intro input inputValid
  unfold expressionName
  split
  · exact booleanIdentifier_validFor input inputValid
  · exact identifier_validFor .expression input inputValid

/-- Expression-name parsing preserves every ordinary token window. -/
theorem expressionName_preservesTokenWindow :
    Parser.PreservesTokenWindow expressionName := by
  intro input
  unfold expressionName
  split
  · exact booleanIdentifier_preservesTokenWindow input
  · exact identifier_preservesTokenWindow .expression input

theorem expressionName_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess expressionName :=
  expressionName_preservesTokenWindow.preservesTokensOnSuccess

/-- A successful expression name consumes exactly its current token. -/
theorem expressionName_ok_state_shape {input next : State}
    {name : Identifier} (parsed : expressionName input = .ok name next) :
    ∃ token, input.peek? = some token ∧ token.span = name.span ∧
      next.tokens = input.tokens ∧ next.cursor = input.cursor + 1 := by
  unfold expressionName at parsed
  split at parsed
  · unfold booleanIdentifier at parsed
    cases found : input.peek? with
    | none => simp [found, rejectAt] at parsed
    | some token =>
        rcases token with ⟨span, kind⟩
        cases kind <;> simp only [found] at parsed
        all_goals try { unfold rejectAt at parsed; contradiction }
        case keyword keyword =>
          cases keyword <;> simp only at parsed
          all_goals try { unfold rejectAt at parsed; contradiction }
          all_goals cases parsed
          all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact identifier_ok_state_shape .expression parsed

/-- Successful expression-name parsing never rewinds the cursor. -/
theorem expressionName_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess expressionName := by
  intro input name next parsed
  unfold expressionName at parsed
  split at parsed
  · exact booleanIdentifier_cursorMonotoneOnSuccess
      input name next parsed
  · exact identifier_cursorMonotoneOnSuccess .expression
      input name next parsed

theorem expressionName_cursor_lt_onSuccess {input next : State}
    {name : Identifier} (parsed : expressionName input = .ok name next) :
    input.cursor < next.cursor := by
  rw [(expressionName_ok_state_shape parsed).choose_spec.2.2.2]
  simp

/-- An expression name starts at its ordinary or Boolean name token. -/
theorem expressionName_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess expressionName (·.span) := by
  intro input name next parsed
  unfold expressionName at parsed
  split at parsed
  · exact booleanIdentifier_startsAtCurrentTokenOnSuccess
      input name next parsed
  · rcases identifier_ok_state_shape .expression parsed with
      ⟨token, found, span, _tokens, _cursor⟩
    exact ⟨token, found, congrArg SourceSpan.startByte span⟩

/-- Literal-expression parsing retains both equal literal ranges. -/
theorem literalExpression_validFor
    (statementValid : SourceFile → Statement → Prop) :
    literalExpression.ValidFor (Expr.ValidFor statementValid) := by
  unfold literalExpression
  apply Parser.bind_validFor_of_value coreLiteral_validFor
  intro literal input inputValid literalValid
  exact ⟨Expr.ValidFor.literal literalValid literalValid, inputValid, rfl⟩

/-- Literal expressions preserve every ordinary token window. -/
theorem literalExpression_preservesTokenWindow :
    Parser.PreservesTokenWindow literalExpression := by
  unfold literalExpression
  apply Parser.bind_preservesTokenWindow coreLiteral_preservesTokenWindow
  intro literal
  exact Parser.pure_preservesTokenWindow _

theorem literalExpression_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess literalExpression :=
  literalExpression_preservesTokenWindow.preservesTokensOnSuccess

/-- Literal-expression parsing never rewinds the cursor. -/
theorem literalExpression_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess literalExpression := by
  unfold literalExpression
  apply Parser.bind_cursorMonotoneOnSuccess
    coreLiteral_cursorMonotoneOnSuccess
  intro literal
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- A literal expression starts at its literal token. -/
theorem literalExpression_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess literalExpression (·.span) := by
  unfold literalExpression
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    coreLiteral_startsAtCurrentTokenOnSuccess
  intro literal input value final parsed
  cases parsed
  rfl

/-- Identifier-expression parsing retains both equal name ranges. -/
theorem identifierExpression_validFor
    (statementValid : SourceFile → Statement → Prop) :
    identifierExpression.ValidFor (Expr.ValidFor statementValid) := by
  unfold identifierExpression
  apply Parser.bind_validFor_of_value expressionName_validFor
  intro name input inputValid nameValid
  exact ⟨Expr.ValidFor.identifier nameValid nameValid, inputValid, rfl⟩

/-- Identifier expressions preserve every ordinary token window. -/
theorem identifierExpression_preservesTokenWindow :
    Parser.PreservesTokenWindow identifierExpression := by
  unfold identifierExpression
  apply Parser.bind_preservesTokenWindow expressionName_preservesTokenWindow
  intro name
  exact Parser.pure_preservesTokenWindow _

theorem identifierExpression_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess identifierExpression :=
  identifierExpression_preservesTokenWindow.preservesTokensOnSuccess

/-- Identifier-expression parsing never rewinds the cursor. -/
theorem identifierExpression_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess identifierExpression := by
  unfold identifierExpression
  apply Parser.bind_cursorMonotoneOnSuccess
    expressionName_cursorMonotoneOnSuccess
  intro name
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- An identifier expression starts at its name token. -/
theorem identifierExpression_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess identifierExpression (·.span) := by
  unfold identifierExpression
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    expressionName_startsAtCurrentTokenOnSuccess
  intro name input value final parsed
  cases parsed
  rfl

/-- Proxy expressions retain their marker, inner type, and outer cover. -/
theorem proxyExpression_validFor
    (statementValid : SourceFile → Statement → Prop) :
    proxyExpression.ValidFor (Expr.ValidFor statementValid) := by
  have weak : proxyExpression.ValidFor (fun _ _ => True) := by
    unfold proxyExpression
    apply Parser.bind_validFor (symbol_validFor .at .expression)
    intro marker
    apply Parser.bind_validFor typeExpr_validFor
    intro type
    exact Parser.pure_validFor _ (fun _ _ => True) (fun _ => trivial)
  intro input inputValid
  have weakResult := weak input inputValid
  cases parsed : proxyExpression input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [parsed] at weakResult
      exact weakResult
  | ok expression final =>
      rw [parsed] at weakResult
      have stages := parsed
      unfold proxyExpression at stages
      rcases atomBind_ok_components stages with
        ⟨marker, afterMarker, markerResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨type, afterType, typeResult, finished⟩
      have markerContract := symbol_validFor .at .expression input inputValid
      rw [markerResult] at markerContract
      have typeContract := typeExpr_validFor afterMarker markerContract.2.1
      rw [typeResult] at typeContract
      have markerSpanValid : marker.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using markerContract.1
      have typeValidInput : TypeExpr.ValidFor input.file type := by
        simpa [markerContract.2.2] using typeContract.1
      rcases typeExpr_startsAtCurrentTokenOnSuccess
          afterMarker type afterType typeResult with
        ⟨typeToken, typeFound, typeStart⟩
      have markerShape :=
        symbol_ok_state_shape .at .expression markerResult
      have advanced : input.advance? = some (marker, afterMarker) := by
        unfold State.advance?
        rw [markerShape.1, markerShape.2]
        rfl
      have markerBeforeType :
          marker.span.endByte ≤ type.span.startByte := by
        rw [← typeStart]
        exact inputValid.consumed_end_le_peek_start_after_advance
          advanced typeFound
      have outerValid :
          (SourceSpan.cover marker.span type.span).ValidFor input.file := by
        apply SourceSpan.cover_validFor markerSpanValid
          typeValidInput.span_valid
        exact Nat.le_trans markerSpanValid.2.1
          (Nat.le_trans markerBeforeType typeValidInput.span_valid.2.1)
      cases finished
      exact ⟨Expr.ValidFor.proxy outerValid markerSpanValid typeValidInput,
        weakResult.2.1, weakResult.2.2⟩

/-- Proxy-expression parsing preserves every ordinary token window. -/
theorem proxyExpression_preservesTokenWindow :
    Parser.PreservesTokenWindow proxyExpression := by
  unfold proxyExpression
  apply Parser.bind_preservesTokenWindow
    (symbol_preservesTokenWindow .at .expression)
  intro marker
  apply Parser.bind_preservesTokenWindow typeExpr_preservesTokenWindow
  intro type
  exact Parser.pure_preservesTokenWindow _

theorem proxyExpression_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess proxyExpression :=
  proxyExpression_preservesTokenWindow.preservesTokensOnSuccess

/-- Successful proxy-expression parsing never rewinds the cursor. -/
theorem proxyExpression_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess proxyExpression := by
  unfold proxyExpression
  apply Parser.bind_cursorMonotoneOnSuccess
    (symbol_cursorMonotoneOnSuccess .at .expression)
  intro marker
  apply Parser.bind_cursorMonotoneOnSuccess
    typeExpr_cursorMonotoneOnSuccess
  intro type
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- A proxy expression starts at its current `@` token. -/
theorem proxyExpression_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess proxyExpression (·.span) := by
  unfold proxyExpression
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (symbol_startsAtCurrentTokenOnSuccess .at .expression)
  intro marker input expression final parsed
  rcases atomBind_ok_components parsed with
    ⟨type, afterType, typeResult, finished⟩
  cases finished
  rfl

private theorem optionalDotConstructorArguments_validFor
    (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested) :
    (optionalDotConstructorArguments nested).ValidFor
      (Option.ValidFor
        (DelimitedList.ValidFor (Expr.ValidFor statementValid))) := by
  unfold optionalDotConstructorArguments
  apply Parser.bind_validFor getState_validFor
  intro observed
  split
  · apply Parser.bind_validFor_of_value
      (delimitedNoTrailing_validFor (Expr.ValidFor statementValid)
        .leftParen .rightParen true nested .expression .expression
        nestedValid nestedPreserves)
    intro values input inputValid valuesValid
    exact ⟨by simpa only [Option.ValidFor] using valuesValid,
      inputValid, rfl⟩
  · exact Parser.pure_validFor none _ (fun _ => trivial)

private theorem optionalDotConstructorArguments_preservesTokenWindow
    (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow
      (optionalDotConstructorArguments nested) := by
  unfold optionalDotConstructorArguments
  apply Parser.bind_preservesTokenWindow getState_preservesTokenWindow
  intro observed
  split
  · apply Parser.bind_preservesTokenWindow
      (delimitedWithPolicy_preservesTokenWindow .leftParen .rightParen
        true false nested .expression .expression nestedPreserves)
    intro values
    exact Parser.pure_preservesTokenWindow _
  · exact Parser.pure_preservesTokenWindow none

private theorem optionalDotConstructorArguments_cursorMonotoneOnSuccess
    (nested : Parser Expr) :
    Parser.CursorMonotoneOnSuccess
      (optionalDotConstructorArguments nested) := by
  unfold optionalDotConstructorArguments
  apply Parser.bind_cursorMonotoneOnSuccess getState_cursorMonotoneOnSuccess
  intro observed
  split
  · apply Parser.bind_cursorMonotoneOnSuccess
      (delimitedNoTrailing_cursorMonotoneOnSuccess .leftParen .rightParen
        true nested .expression .expression)
    intro values
    exact Parser.pure_cursorMonotoneOnSuccess _
  · exact Parser.pure_cursorMonotoneOnSuccess none

private theorem optionalDotConstructorArguments_some_starts
    (nested : Parser Expr) {input next : State}
    {values : DelimitedList Expr}
    (parsed : optionalDotConstructorArguments nested input =
      .ok (some values) next) :
    ∃ token, input.peek? = some token ∧
      token.span.startByte = values.span.startByte := by
  unfold optionalDotConstructorArguments at parsed
  rcases atomBind_ok_components parsed with
    ⟨observed, afterState, stateResult, rest⟩
  unfold getState at stateResult
  cases stateResult
  split at rest
  · rcases atomBind_ok_components rest with
      ⟨arguments, afterArguments, argumentsResult, finished⟩
    have starts := delimitedNoTrailing_startsAtCurrentTokenOnSuccess
      .leftParen .rightParen true nested .expression .expression
      input arguments afterArguments argumentsResult
    cases finished
    exact starts
  · cases rest

private theorem dotConstructor_weakValidFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested) :
    (dotConstructor nested).ValidFor (fun _ _ => True) := by
  have argumentsWeak :=
    (optionalDotConstructorArguments_validFor nested statementValid
      nestedValid nestedPreserves).mono (fun _ _ _ => trivial)
  unfold dotConstructor
  apply Parser.bind_validFor (symbol_validFor .dot .expression)
  intro dot
  apply Parser.bind_validFor expressionName_validFor
  intro name
  apply Parser.bind_validFor argumentsWeak
  intro arguments
  exact Parser.pure_validFor _ (fun _ _ => True) (fun _ => trivial)

/-- Leading-dot expressions retain their name, arguments, and outer cover. -/
theorem dotConstructor_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested) :
    (dotConstructor nested).ValidFor (Expr.ValidFor statementValid) := by
  intro input inputValid
  have weak := dotConstructor_weakValidFor nested statementValid
    nestedValid nestedPreserves input inputValid
  cases parsed : dotConstructor nested input with
  | invariant error => trivial
  | reject failure rejected => rw [parsed] at weak; exact weak
  | ok result final =>
      rw [parsed] at weak
      have stages := parsed
      unfold dotConstructor at stages
      rcases atomBind_ok_components stages with
        ⟨dot, afterDot, dotResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨name, afterName, nameResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨arguments, afterArguments, argumentsResult, finished⟩
      have dotReply := symbol_validFor .dot .expression input inputValid
      rw [dotResult] at dotReply
      have nameReply := expressionName_validFor afterDot dotReply.2.1
      rw [nameResult] at nameReply
      have argumentsReply := optionalDotConstructorArguments_validFor
        nested statementValid nestedValid nestedPreserves
        afterName nameReply.2.1
      rw [argumentsResult] at argumentsReply
      have dotSpanValid : dot.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using dotReply.1
      have nameSpanValid : name.span.ValidFor input.file := by
        simpa only [Located.ValidFor, dotReply.2.2] using nameReply.1
      have argumentsValid : Option.ValidFor
          (DelimitedList.ValidFor (Expr.ValidFor statementValid))
          input.file arguments := by
        simpa [nameReply.2.2, dotReply.2.2] using argumentsReply.1
      have dotShape := symbol_ok_state_shape .dot .expression dotResult
      rcases expressionName_ok_state_shape nameResult with
        ⟨nameToken, nameFound, nameTokenSpan, nameTokens, nameCursor⟩
      have dotAdvanced : input.advance? = some (dot, afterDot) := by
        unfold State.advance?
        rw [dotShape.1, dotShape.2]
        rfl
      have dotBeforeName :=
        inputValid.consumed_end_le_peek_start_after_advance
          dotAdvanced nameFound
      have orderedName : dot.span.startByte ≤ name.span.endByte :=
        Nat.le_trans dotSpanValid.2.1 (Nat.le_trans
          (by simpa [nameTokenSpan] using dotBeforeName)
          nameSpanValid.2.1)
      cases arguments with
      | none =>
          cases finished
          exact ⟨Expr.ValidFor.dotConstructor
            (SourceSpan.cover_validFor dotSpanValid nameSpanValid orderedName)
            dotSpanValid nameSpanValid (by simp) (by simp),
            weak.2.1, weak.2.2⟩
      | some values =>
          have valuesValid : DelimitedList.ValidFor
              (Expr.ValidFor statementValid) input.file values := by
            simpa only [Option.ValidFor] using argumentsValid
          rcases optionalDotConstructorArguments_some_starts nested
              argumentsResult with ⟨opening, openingFound, valuesStart⟩
          have nameAtAfterName :
              afterName.tokens[afterDot.cursor]? = some nameToken := by
            rw [nameTokens]
            exact State.getElem?_eq_some_of_peek?_eq_some nameFound
          have openingAt :=
            State.getElem?_eq_some_of_peek?_eq_some openingFound
          have nameBeforeValues :=
            nameReply.2.1.token_end_le_token_start_of_getElem?_lt
              nameAtAfterName openingAt (by rw [nameCursor]; simp)
          have orderedValues : dot.span.startByte ≤ values.span.endByte :=
            Nat.le_trans orderedName (Nat.le_trans
              (by simpa [nameTokenSpan, valuesStart] using nameBeforeValues)
              valuesValid.1.2.1)
          cases finished
          refine ⟨Expr.ValidFor.dotConstructor
            (SourceSpan.cover_validFor dotSpanValid valuesValid.1
              orderedValues) dotSpanValid nameSpanValid ?_ ?_,
            weak.2.1, weak.2.2⟩
          · intro retained member
            simp at member
            subst retained
            exact valuesValid.1
          · intro retained retainedMember argument argumentMember
            simp at retainedMember
            subst retained
            exact valuesValid.2 argument argumentMember

/-- Leading-dot expression parsing preserves every ordinary token window. -/
theorem dotConstructor_preservesTokenWindow (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (dotConstructor nested) := by
  unfold dotConstructor
  apply Parser.bind_preservesTokenWindow
    (symbol_preservesTokenWindow .dot .expression)
  intro dot
  apply Parser.bind_preservesTokenWindow expressionName_preservesTokenWindow
  intro name
  apply Parser.bind_preservesTokenWindow
    (optionalDotConstructorArguments_preservesTokenWindow
      nested nestedPreserves)
  intro arguments
  exact Parser.pure_preservesTokenWindow _

theorem dotConstructor_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokensOnSuccess (dotConstructor nested) :=
  (dotConstructor_preservesTokenWindow nested
    nestedPreserves).preservesTokensOnSuccess

/-- Leading-dot expression parsing never rewinds the cursor. -/
theorem dotConstructor_cursorMonotoneOnSuccess (nested : Parser Expr) :
    Parser.CursorMonotoneOnSuccess (dotConstructor nested) := by
  unfold dotConstructor
  apply Parser.bind_cursorMonotoneOnSuccess
    (symbol_cursorMonotoneOnSuccess .dot .expression)
  intro dot
  apply Parser.bind_cursorMonotoneOnSuccess
    expressionName_cursorMonotoneOnSuccess
  intro name
  apply Parser.bind_cursorMonotoneOnSuccess
    (optionalDotConstructorArguments_cursorMonotoneOnSuccess nested)
  intro arguments
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- A leading-dot expression starts at its dot token. -/
theorem dotConstructor_startsAtCurrentTokenOnSuccess
    (nested : Parser Expr) :
    Parser.StartsAtCurrentTokenOnSuccess
      (dotConstructor nested) (·.span) := by
  unfold dotConstructor
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (symbol_startsAtCurrentTokenOnSuccess .dot .expression)
  intro dot input value final parsed
  rcases atomBind_ok_components parsed with
    ⟨name, afterName, nameResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨arguments, afterArguments, argumentsResult, finished⟩
  cases finished
  rfl

/-- Closing a tuple retains its opening token and accumulated expressions. -/
theorem closeTuple_validFor
    (statementValid : SourceFile → Statement → Prop)
    (opening : Token) (elementsRev : List Expr) {input : State}
    {openingIndex : Nat} (inputValid : input.ValidFor)
    (openingFound : input.tokens[openingIndex]? = some opening)
    (openingBefore : openingIndex < input.cursor)
    (elementsValid : List.ValidFor (Expr.ValidFor statementValid)
      input.file elementsRev) :
    (closeTuple opening elementsRev input).ValidFor input
      (Expr.ValidFor statementValid) := by
  unfold closeTuple
  simp only [bind]
  cases closingResult : symbol .rightParen .expression input with
  | invariant error => trivial
  | reject failure rejected =>
      have valid := symbol_validFor .rightParen .expression input inputValid
      rw [closingResult] at valid
      exact valid
  | ok closing afterClosing =>
      have closingValid := symbol_validFor .rightParen .expression
        input inputValid
      rw [closingResult] at closingValid
      have closingShape := symbol_ok_state_shape .rightParen .expression
        closingResult
      have closingFound :=
        State.getElem?_eq_some_of_peek?_eq_some closingShape.1
      have openingValid :=
        inputValid.token_span_validFor_of_getElem?_eq_some openingFound
      have closingSpanValid : closing.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using closingValid.1
      have openingBeforeClosing :=
        inputValid.token_end_le_token_start_of_getElem?_lt openingFound
          closingFound openingBefore
      have outerValid := SourceSpan.cover_validFor openingValid
        closingSpanValid (Nat.le_trans openingValid.2.1
          (Nat.le_trans openingBeforeClosing closingSpanValid.2.1))
      cases elementsRev with
      | nil =>
          exact ⟨Expr.ValidFor.tuple outerValid outerValid
            (by simp), closingValid.2.1, closingValid.2.2⟩
      | cons only tail =>
          cases tail with
          | nil =>
              exact ⟨Expr.ValidFor.group outerValid
                (elementsValid only (by simp)), closingValid.2.1,
                closingValid.2.2⟩
          | cons second rest =>
              exact ⟨Expr.ValidFor.tuple outerValid outerValid
                (by
                  intro element member
                  exact elementsValid element (by
                    simpa only [List.mem_reverse] using member)),
                closingValid.2.1, closingValid.2.2⟩

/-- Closing an expression tuple preserves every ordinary token window. -/
theorem closeTuple_preservesTokenWindow (opening : Token)
    (elementsRev : List Expr) :
    Parser.PreservesTokenWindow (closeTuple opening elementsRev) := by
  unfold closeTuple
  apply Parser.bind_preservesTokenWindow
    (symbol_preservesTokenWindow .rightParen .expression)
  intro closing
  cases elementsRev with
  | nil => exact Parser.pure_preservesTokenWindow _
  | cons only tail =>
      cases tail <;> exact Parser.pure_preservesTokenWindow _

theorem closeTuple_preservesTokensOnSuccess (opening : Token)
    (elementsRev : List Expr) :
    Parser.PreservesTokensOnSuccess (closeTuple opening elementsRev) :=
  (closeTuple_preservesTokenWindow opening
    elementsRev).preservesTokensOnSuccess

/-- Closing an expression tuple never rewinds the cursor. -/
theorem closeTuple_cursorMonotoneOnSuccess (opening : Token)
    (elementsRev : List Expr) :
    Parser.CursorMonotoneOnSuccess (closeTuple opening elementsRev) := by
  unfold closeTuple
  apply Parser.bind_cursorMonotoneOnSuccess
    (symbol_cursorMonotoneOnSuccess .rightParen .expression)
  intro closing
  cases elementsRev with
  | nil => exact Parser.pure_cursorMonotoneOnSuccess _
  | cons only tail =>
      cases tail <;> exact Parser.pure_cursorMonotoneOnSuccess _

/-- Closing retains the opening parenthesis as the result start. -/
theorem closeTuple_preservesOpeningStartOnSuccess
    (opening : Token) (elementsRev : List Expr)
    {input final : State} {expression : Expr}
    (parsed : closeTuple opening elementsRev input =
      .ok expression final) :
    expression.span.startByte = opening.span.startByte := by
  unfold closeTuple at parsed
  rcases atomBind_ok_components parsed with
    ⟨closing, afterClosing, _closingResult, finished⟩
  cases elementsRev with
  | nil => cases finished; rfl
  | cons only tail =>
      cases tail with
      | nil => cases finished; rfl
      | cons second rest => cases finished; rfl

/-- The result ends at the current closing-parenthesis token. -/
theorem closeTuple_endsAtCurrentTokenOnSuccess
    (opening : Token) (elementsRev : List Expr)
    {input final : State} {expression : Expr}
    (parsed : closeTuple opening elementsRev input =
      .ok expression final) :
    ∃ closing, input.peek? = some closing ∧
      closing.span.endByte = expression.span.endByte := by
  unfold closeTuple at parsed
  rcases atomBind_ok_components parsed with
    ⟨closing, afterClosing, closingResult, finished⟩
  have found :=
    (symbol_ok_state_shape .rightParen .expression closingResult).1
  cases elementsRev with
  | nil => cases finished; exact ⟨closing, found, rfl⟩
  | cons only tail =>
      cases tail with
      | nil => cases finished; exact ⟨closing, found, rfl⟩
      | cons second rest =>
          cases finished
          exact ⟨closing, found, rfl⟩

/-- The closing parenthesis is the final consumed token. -/
theorem closeTuple_endsAtLastConsumedTokenOnSuccess
    (opening : Token) (elementsRev : List Expr)
    {input final : State} {expression : Expr}
    (parsed : closeTuple opening elementsRev input =
      .ok expression final) :
    ∃ closing, final.tokens[final.cursor - 1]? = some closing ∧
      closing.span.endByte = expression.span.endByte := by
  unfold closeTuple at parsed
  rcases atomBind_ok_components parsed with
    ⟨closing, afterClosing, closingResult, finished⟩
  have shape := symbol_ok_state_shape .rightParen .expression closingResult
  have indexed := State.getElem?_eq_some_of_peek?_eq_some shape.1
  cases elementsRev with
  | nil => cases finished; exact ⟨closing, by simpa [shape.2] using indexed, rfl⟩
  | cons only tail =>
      cases tail with
      | nil => cases finished; exact ⟨closing, by simpa [shape.2] using indexed, rfl⟩
      | cons second rest =>
          cases finished
          exact ⟨closing, by simpa [shape.2] using indexed, rfl⟩

/-- The tuple-tail loop retains its opening and accumulated expressions. -/
theorem tupleTail_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested)
    (opening : Token) : ∀ fuel elementsRev input openingIndex,
    input.ValidFor →
    input.tokens[openingIndex]? = some opening →
    openingIndex < input.cursor →
    List.ValidFor (Expr.ValidFor statementValid) input.file elementsRev →
    (tupleTail nested opening fuel elementsRev input).ValidFor input
      (Expr.ValidFor statementValid) := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel inductionHypothesis =>
      intro elementsRev input openingIndex inputValid openingFound
        openingBefore elementsValid
      unfold tupleTail
      cases commaResult : symbol .comma .expression input with
      | invariant error => trivial
      | reject failure rejected =>
          have valid := symbol_validFor .comma .expression input inputValid
          rw [commaResult] at valid
          exact valid
      | ok comma afterComma =>
          have commaValid := symbol_validFor .comma .expression input
            inputValid
          rw [commaResult] at commaValid
          have commaShape := symbol_ok_state_shape .comma .expression
            commaResult
          have openingFoundAfter :
              afterComma.tokens[openingIndex]? = some opening := by
            simpa [commaShape.2] using openingFound
          have openingBeforeAfter : openingIndex < afterComma.cursor := by
            simpa [commaShape.2] using Nat.lt_succ_of_lt openingBefore
          have elementsValidAfter : List.ValidFor
              (Expr.ValidFor statementValid) afterComma.file
              elementsRev := by
            simpa [commaValid.2.2] using elementsValid
          simp only
          split
          · exact (closeTuple_validFor statementValid opening elementsRev
                commaValid.2.1 openingFoundAfter openingBeforeAfter
                elementsValidAfter).of_file_eq commaValid.2.2
          · cases nestedResult : nested afterComma with
            | invariant error => trivial
            | reject failure rejected =>
                have valid := nestedValid afterComma commaValid.2.1
                rw [nestedResult] at valid
                exact valid.of_file_eq commaValid.2.2
            | ok value next =>
                have valueValid := nestedValid afterComma commaValid.2.1
                rw [nestedResult] at valueValid
                simp only
                split
                · have tokensEq := nestedPreserves afterComma value next
                      nestedResult
                  have openingFoundNext :
                      next.tokens[openingIndex]? = some opening := by
                    simpa [tokensEq] using openingFoundAfter
                  have openingBeforeNext : openingIndex < next.cursor :=
                    Nat.lt_trans openingBeforeAfter (by omega)
                  have accumulatedValid : List.ValidFor
                      (Expr.ValidFor statementValid) next.file
                      (value :: elementsRev) := by
                    intro retained member
                    rcases List.mem_cons.mp member with rfl | member
                    · simpa [valueValid.2.2] using valueValid.1
                    · simpa [valueValid.2.2] using
                        elementsValidAfter retained member
                  split
                  · exact (inductionHypothesis (value :: elementsRev) next
                        openingIndex valueValid.2.1 openingFoundNext
                        openingBeforeNext accumulatedValid).of_file_eq
                          (valueValid.2.2.trans commaValid.2.2)
                  · exact (closeTuple_validFor statementValid opening
                        (value :: elementsRev) valueValid.2.1
                        openingFoundNext openingBeforeNext
                        accumulatedValid).of_file_eq
                          (valueValid.2.2.trans commaValid.2.2)
                · trivial

/-- The tuple-tail loop preserves the nested parser's token window. -/
theorem tupleTail_preservesTokenWindow (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested)
    (opening : Token) : ∀ fuel elementsRev,
    Parser.PreservesTokenWindow
      (tupleTail nested opening fuel elementsRev) := by
  intro fuel
  induction fuel with
  | zero =>
      intro elementsRev input
      trivial
  | succ fuel inductionHypothesis =>
      intro elementsRev input
      unfold tupleTail
      have commaShape := symbol_preservesTokenWindow .comma .expression input
      cases commaResult : symbol .comma .expression input with
      | invariant error => trivial
      | reject failure rejected =>
          rw [commaResult] at commaShape
          exact commaShape
      | ok comma afterComma =>
          rw [commaResult] at commaShape
          simp only
          split
          · exact (closeTuple_preservesTokenWindow opening elementsRev
                afterComma).trans commaShape
          · have nestedShape := nestedPreserves afterComma
            cases nestedResult : nested afterComma with
            | invariant error => trivial
            | reject failure rejected =>
                rw [nestedResult] at nestedShape
                exact nestedShape.trans commaShape
            | ok value next =>
                rw [nestedResult] at nestedShape
                simp only
                split
                · split
                  · exact (inductionHypothesis (value :: elementsRev)
                        next).trans (nestedShape.trans commaShape)
                  · exact (closeTuple_preservesTokenWindow opening
                        (value :: elementsRev) next).trans
                          (nestedShape.trans commaShape)
                · trivial

theorem tupleTail_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested)
    (opening : Token) (fuel : Nat) (elementsRev : List Expr) :
    Parser.PreservesTokensOnSuccess
      (tupleTail nested opening fuel elementsRev) :=
  (tupleTail_preservesTokenWindow nested nestedPreserves opening
    fuel elementsRev).preservesTokensOnSuccess

/-- The tuple-tail loop never rewinds the parser cursor. -/
theorem tupleTail_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedMonotone : Parser.CursorMonotoneOnSuccess nested)
    (opening : Token) : ∀ fuel elementsRev,
    Parser.CursorMonotoneOnSuccess
      (tupleTail nested opening fuel elementsRev) := by
  intro fuel
  induction fuel with
  | zero =>
      intro elementsRev input expression final parsed
      contradiction
  | succ fuel inductionHypothesis =>
      intro elementsRev input expression final parsed
      unfold tupleTail at parsed
      cases commaResult : symbol .comma .expression input with
      | invariant error => simp [commaResult] at parsed
      | reject failure rejected => simp [commaResult] at parsed
      | ok comma afterComma =>
          simp only [commaResult] at parsed
          have commaMonotone := symbol_cursorMonotoneOnSuccess .comma
            .expression input comma afterComma commaResult
          split at parsed
          · exact Nat.le_trans commaMonotone
              (closeTuple_cursorMonotoneOnSuccess opening elementsRev
                afterComma expression final parsed)
          · cases nestedResult : nested afterComma with
            | invariant error => simp [nestedResult] at parsed
            | reject failure rejected => simp [nestedResult] at parsed
            | ok value next =>
                simp only [nestedResult] at parsed
                have valueMonotone := nestedMonotone afterComma value next
                  nestedResult
                split at parsed
                · split at parsed
                  · exact Nat.le_trans commaMonotone
                      (Nat.le_trans valueMonotone
                        (inductionHypothesis (value :: elementsRev)
                          next expression final parsed))
                  · exact Nat.le_trans commaMonotone
                      (Nat.le_trans valueMonotone
                        (closeTuple_cursorMonotoneOnSuccess opening
                          (value :: elementsRev) next expression final parsed))
                · contradiction

/-- Every successful tuple-tail result keeps its opening-parenthesis start. -/
theorem tupleTail_preservesOpeningStartOnSuccess
    (nested : Parser Expr) (opening : Token) :
    ∀ fuel elementsRev input expression final,
      tupleTail nested opening fuel elementsRev input =
        .ok expression final →
      expression.span.startByte = opening.span.startByte := by
  intro fuel
  induction fuel with
  | zero => intros; contradiction
  | succ fuel inductionHypothesis =>
      intro elementsRev input expression final parsed
      unfold tupleTail at parsed
      cases commaResult : symbol .comma .expression input with
      | invariant error => simp [commaResult] at parsed
      | reject failure rejected => simp [commaResult] at parsed
      | ok comma afterComma =>
          simp only [commaResult] at parsed
          split at parsed
          · exact closeTuple_preservesOpeningStartOnSuccess opening
              elementsRev parsed
          · cases nestedResult : nested afterComma with
            | invariant error => simp [nestedResult] at parsed
            | reject failure rejected => simp [nestedResult] at parsed
            | ok value next =>
                simp only [nestedResult] at parsed
                split at parsed
                · split at parsed
                  · exact inductionHypothesis (value :: elementsRev)
                      next expression final parsed
                  · exact closeTuple_preservesOpeningStartOnSuccess
                      opening (value :: elementsRev) parsed
                · contradiction

/-- A successful tuple tail ends at its final consumed parenthesis. -/
theorem tupleTail_endsAtLastConsumedTokenOnSuccess
    (nested : Parser Expr) (opening : Token) :
    ∀ fuel elementsRev input expression final,
      tupleTail nested opening fuel elementsRev input =
        .ok expression final →
      ∃ closing, final.tokens[final.cursor - 1]? = some closing ∧
        closing.span.endByte = expression.span.endByte := by
  intro fuel
  induction fuel with
  | zero => intros; contradiction
  | succ fuel inductionHypothesis =>
      intro elementsRev input expression final parsed
      unfold tupleTail at parsed
      cases commaResult : symbol .comma .expression input with
      | invariant error => simp [commaResult] at parsed
      | reject failure rejected => simp [commaResult] at parsed
      | ok comma afterComma =>
          simp only [commaResult] at parsed
          split at parsed
          · exact closeTuple_endsAtLastConsumedTokenOnSuccess opening
              elementsRev parsed
          · cases nestedResult : nested afterComma with
            | invariant error => simp [nestedResult] at parsed
            | reject failure rejected => simp [nestedResult] at parsed
            | ok value next =>
                simp only [nestedResult] at parsed
                split at parsed
                · split at parsed
                  · exact inductionHypothesis (value :: elementsRev)
                      next expression final parsed
                  · exact closeTuple_endsAtLastConsumedTokenOnSuccess
                      opening (value :: elementsRev) parsed
                · contradiction

/-- Parenthesized expressions retain delimiters and every nested range. -/
theorem parenthesized_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested) :
    (parenthesized nested).ValidFor (Expr.ValidFor statementValid) := by
  intro input inputValid
  unfold parenthesized
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => trivial
  | reject failure rejected =>
      have valid := symbol_validFor .leftParen .expression input inputValid
      rw [openingResult] at valid
      exact valid
  | ok opening afterOpening =>
      have openingValid := symbol_validFor .leftParen .expression input
        inputValid
      rw [openingResult] at openingValid
      have openingShape := symbol_ok_state_shape .leftParen .expression
        openingResult
      have openingFound :=
        State.getElem?_eq_some_of_peek?_eq_some openingShape.1
      have openingFoundAfter :
          afterOpening.tokens[input.cursor]? = some opening := by
        simpa [openingShape.2] using openingFound
      have openingBeforeAfter : input.cursor < afterOpening.cursor := by
        rw [openingShape.2]
        simp
      simp only
      split
      · exact (closeTuple_validFor statementValid opening []
            openingValid.2.1 openingFoundAfter openingBeforeAfter
            (by simp [List.ValidFor])).of_file_eq openingValid.2.2
      · cases nestedResult : nested afterOpening with
        | invariant error => trivial
        | reject failure rejected =>
            have valid := nestedValid afterOpening openingValid.2.1
            rw [nestedResult] at valid
            exact valid.of_file_eq openingValid.2.2
        | ok first next =>
            have firstValid := nestedValid afterOpening openingValid.2.1
            rw [nestedResult] at firstValid
            simp only
            split
            · trivial
            · have tokensEq := nestedPreserves afterOpening first next
                  nestedResult
              have openingFoundNext :
                  next.tokens[input.cursor]? = some opening := by
                simpa [tokensEq] using openingFoundAfter
              have openingBeforeNext : input.cursor < next.cursor :=
                Nat.lt_trans openingBeforeAfter (by omega)
              have accumulatedValid : List.ValidFor
                  (Expr.ValidFor statementValid) next.file [first] := by
                intro retained member
                simp only [List.mem_singleton] at member
                subst retained
                simpa [firstValid.2.2] using firstValid.1
              split
              · exact (tupleTail_validFor nested statementValid nestedValid
                    nestedPreserves opening (next.remainingCount + 1)
                    [first] next input.cursor firstValid.2.1
                    openingFoundNext openingBeforeNext accumulatedValid
                  ).of_file_eq (firstValid.2.2.trans openingValid.2.2)
              · exact (closeTuple_validFor statementValid opening [first]
                    firstValid.2.1 openingFoundNext openingBeforeNext
                    accumulatedValid).of_file_eq
                      (firstValid.2.2.trans openingValid.2.2)

/-- Parenthesized parsing preserves every ordinary token window. -/
theorem parenthesized_preservesTokenWindow (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (parenthesized nested) := by
  intro input
  unfold parenthesized
  have openingShape := symbol_preservesTokenWindow .leftParen .expression input
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [openingResult] at openingShape
      exact openingShape
  | ok opening afterOpening =>
      rw [openingResult] at openingShape
      simp only
      split
      · exact (closeTuple_preservesTokenWindow opening []
            afterOpening).trans openingShape
      · have nestedShape := nestedPreserves afterOpening
        cases nestedResult : nested afterOpening with
        | invariant error => trivial
        | reject failure rejected =>
            rw [nestedResult] at nestedShape
            exact nestedShape.trans openingShape
        | ok first next =>
            rw [nestedResult] at nestedShape
            simp only
            split
            · trivial
            · split
              · exact (tupleTail_preservesTokenWindow nested
                    nestedPreserves opening (next.remainingCount + 1)
                    [first] next).trans (nestedShape.trans openingShape)
              · exact (closeTuple_preservesTokenWindow opening
                    [first] next).trans (nestedShape.trans openingShape)

theorem parenthesized_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokensOnSuccess (parenthesized nested) :=
  (parenthesized_preservesTokenWindow nested
    nestedPreserves).preservesTokensOnSuccess

/-- Parenthesized parsing never rewinds the parser cursor. -/
theorem parenthesized_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedMonotone : Parser.CursorMonotoneOnSuccess nested) :
    Parser.CursorMonotoneOnSuccess (parenthesized nested) := by
  intro input expression final parsed
  unfold parenthesized at parsed
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening afterOpening =>
      simp only [openingResult] at parsed
      have openingMonotone := symbol_cursorMonotoneOnSuccess .leftParen
        .expression input opening afterOpening openingResult
      split at parsed
      · exact Nat.le_trans openingMonotone
          (closeTuple_cursorMonotoneOnSuccess opening []
            afterOpening expression final parsed)
      · cases nestedResult : nested afterOpening with
        | invariant error => simp [nestedResult] at parsed
        | reject failure rejected => simp [nestedResult] at parsed
        | ok first next =>
            simp only [nestedResult] at parsed
            have firstMonotone := nestedMonotone afterOpening first next
              nestedResult
            split at parsed
            · contradiction
            · split at parsed
              · exact Nat.le_trans openingMonotone
                  (Nat.le_trans firstMonotone
                    (tupleTail_cursorMonotoneOnSuccess nested
                      nestedMonotone opening (next.remainingCount + 1)
                      [first] next expression final parsed))
              · exact Nat.le_trans openingMonotone
                  (Nat.le_trans firstMonotone
                    (closeTuple_cursorMonotoneOnSuccess opening
                      [first] next expression final parsed))

/-- A parenthesized expression starts at its opening parenthesis. -/
theorem parenthesized_startsAtCurrentTokenOnSuccess (nested : Parser Expr) :
    Parser.StartsAtCurrentTokenOnSuccess
      (parenthesized nested) (fun expression => expression.span) := by
  intro input expression final parsed
  unfold parenthesized at parsed
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening afterOpening =>
      simp only [openingResult] at parsed
      have found :=
        (symbol_ok_state_shape .leftParen .expression openingResult).1
      split at parsed
      · have start := closeTuple_preservesOpeningStartOnSuccess
            opening [] parsed
        exact ⟨opening, found, start.symm⟩
      · cases nestedResult : nested afterOpening with
        | invariant error => simp [nestedResult] at parsed
        | reject failure rejected => simp [nestedResult] at parsed
        | ok first next =>
            simp only [nestedResult] at parsed
            split at parsed
            · contradiction
            · split at parsed
              · have start := tupleTail_preservesOpeningStartOnSuccess
                    nested opening (next.remainingCount + 1) [first]
                    next expression final parsed
                exact ⟨opening, found, start.symm⟩
              · have start := closeTuple_preservesOpeningStartOnSuccess
                    opening [first] parsed
                exact ⟨opening, found, start.symm⟩

/-- A parenthesized expression ends at its final consumed parenthesis. -/
theorem parenthesized_endsAtLastConsumedTokenOnSuccess
    (nested : Parser Expr) {input final : State} {expression : Expr}
    (parsed : parenthesized nested input = .ok expression final) :
    ∃ closing, final.tokens[final.cursor - 1]? = some closing ∧
      closing.span.endByte = expression.span.endByte := by
  unfold parenthesized at parsed
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening afterOpening =>
      simp only [openingResult] at parsed
      split at parsed
      · exact closeTuple_endsAtLastConsumedTokenOnSuccess opening [] parsed
      · cases nestedResult : nested afterOpening with
        | invariant error => simp [nestedResult] at parsed
        | reject failure rejected => simp [nestedResult] at parsed
        | ok first next =>
            simp only [nestedResult] at parsed
            split at parsed
            · contradiction
            · split at parsed
              · exact tupleTail_endsAtLastConsumedTokenOnSuccess nested
                  opening (next.remainingCount + 1) [first]
                  next expression final parsed
              · exact closeTuple_endsAtLastConsumedTokenOnSuccess
                  opening [first] parsed

/-- Array literals retain their delimiters and every nested expression. -/
theorem arrayLiteral_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedPreserves : Parser.PreservesTokensOnSuccess nested) :
    (arrayLiteral nested).ValidFor (Expr.ValidFor statementValid) := by
  unfold arrayLiteral
  apply Parser.bind_validFor_of_value
    (delimitedNoTrailing_validFor (Expr.ValidFor statementValid)
      .leftBracket .rightBracket true nested .expression .expression
      nestedValid nestedPreserves)
  intro values input inputValid valuesValid
  exact ⟨Expr.ValidFor.array valuesValid.1 valuesValid.1 valuesValid.2,
    inputValid, rfl⟩

/-- Array-literal parsing preserves every ordinary token window. -/
theorem arrayLiteral_preservesTokenWindow (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (arrayLiteral nested) := by
  have valuesWindow : Parser.PreservesTokenWindow
      (delimitedNoTrailing .leftBracket .rightBracket true nested
        .expression .expression) := by
    exact delimitedWithPolicy_preservesTokenWindow .leftBracket .rightBracket
      true false nested .expression .expression nestedPreserves
  unfold arrayLiteral
  apply Parser.bind_preservesTokenWindow valuesWindow
  intro values
  exact Parser.pure_preservesTokenWindow _

theorem arrayLiteral_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedPreserves : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokensOnSuccess (arrayLiteral nested) :=
  (arrayLiteral_preservesTokenWindow nested
    nestedPreserves).preservesTokensOnSuccess

/-- Array-literal parsing never rewinds the parser cursor. -/
theorem arrayLiteral_cursorMonotoneOnSuccess (nested : Parser Expr) :
    Parser.CursorMonotoneOnSuccess (arrayLiteral nested) := by
  unfold arrayLiteral
  apply Parser.bind_cursorMonotoneOnSuccess
    (delimitedNoTrailing_cursorMonotoneOnSuccess .leftBracket .rightBracket
      true nested .expression .expression)
  intro values
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- An array literal starts at its current opening bracket. -/
theorem arrayLiteral_startsAtCurrentTokenOnSuccess (nested : Parser Expr) :
    Parser.StartsAtCurrentTokenOnSuccess
      (arrayLiteral nested) (fun expression => expression.span) := by
  unfold arrayLiteral
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (delimitedNoTrailing_startsAtCurrentTokenOnSuccess .leftBracket
      .rightBracket true nested .expression .expression)
  intro values input expression final parsed
  cases parsed
  rfl

/-- The array expression retains the complete delimited-list endpoint. -/
theorem arrayLiteral_retainsDelimitedEndOnSuccess (nested : Parser Expr)
    {input final : State} {expression : Expr}
    (parsed : arrayLiteral nested input = .ok expression final) :
    ∃ values, expression.value = .array values ∧
      expression.span.endByte = values.span.endByte := by
  unfold arrayLiteral at parsed
  rcases atomBind_ok_components parsed with
    ⟨values, afterValues, _valuesResult, finished⟩
  cases finished
  exact ⟨values, rfl, rfl⟩

/-- Optional lambda return types retain their arrow-following type syntax. -/
theorem optionalLambdaReturnType_validFor :
    optionalLambdaReturnType.ValidFor
      (Option.ValidFor TypeExpr.ValidFor) := by
  unfold optionalLambdaReturnType
  apply Parser.bind_validFor getState_validFor
  intro observed
  by_cases present : isSymbol observed .arrow
  · simp only [present, ite_true]
    apply Parser.bind_validFor (symbol_validFor .arrow .typeExpr)
    intro arrow
    apply Parser.bind_validFor_of_value typeExpr_validFor
    intro type input inputValid typeValid
    exact ⟨by simpa only [Option.ValidFor] using typeValid,
      inputValid, rfl⟩
  · simp only [present]
    exact Parser.pure_validFor none _ (fun _ => trivial)

/-- Optional lambda return types preserve every ordinary token window. -/
theorem optionalLambdaReturnType_preservesTokenWindow :
    Parser.PreservesTokenWindow optionalLambdaReturnType := by
  unfold optionalLambdaReturnType
  apply Parser.bind_preservesTokenWindow getState_preservesTokenWindow
  intro observed
  by_cases present : isSymbol observed .arrow
  · simp only [present, ite_true]
    apply Parser.bind_preservesTokenWindow
      (symbol_preservesTokenWindow .arrow .typeExpr)
    intro arrow
    apply Parser.bind_preservesTokenWindow typeExpr_preservesTokenWindow
    intro type
    exact Parser.pure_preservesTokenWindow _
  · simp only [present]
    exact Parser.pure_preservesTokenWindow none

theorem optionalLambdaReturnType_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess optionalLambdaReturnType :=
  optionalLambdaReturnType_preservesTokenWindow.preservesTokensOnSuccess

/-- Optional lambda return-type parsing never rewinds the cursor. -/
theorem optionalLambdaReturnType_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess optionalLambdaReturnType := by
  unfold optionalLambdaReturnType
  apply Parser.bind_cursorMonotoneOnSuccess getState_cursorMonotoneOnSuccess
  intro observed
  by_cases present : isSymbol observed .arrow
  · simp only [present, ite_true]
    apply Parser.bind_cursorMonotoneOnSuccess
      (symbol_cursorMonotoneOnSuccess .arrow .typeExpr)
    intro arrow
    apply Parser.bind_cursorMonotoneOnSuccess
      typeExpr_cursorMonotoneOnSuccess
    intro type
    exact Parser.pure_cursorMonotoneOnSuccess _
  · simp only [present]
    exact Parser.pure_cursorMonotoneOnSuccess none

/-- A present lambda return type starts at the token after its arrow. -/
theorem optionalLambdaReturnType_some_startsAfterArrow
    {input final : State} {type : TypeExpr}
    (parsed : optionalLambdaReturnType input = .ok (some type) final) :
    ∃ arrow afterArrow first,
      symbol .arrow .typeExpr input = .ok arrow afterArrow ∧
      afterArrow.peek? = some first ∧
      first.span.startByte = type.span.startByte := by
  unfold optionalLambdaReturnType getState at parsed
  simp only [bind] at parsed
  by_cases present : isSymbol input .arrow
  · simp only [present, ite_true] at parsed
    rcases atomBind_ok_components parsed with
      ⟨arrow, afterArrow, arrowResult, rest⟩
    rcases atomBind_ok_components rest with
      ⟨parsedType, afterType, typeResult, finished⟩
    have typeEq : parsedType = type := by cases finished; rfl
    subst parsedType
    rcases typeExpr_startsAtCurrentTokenOnSuccess
        afterArrow type afterType typeResult with
      ⟨first, firstFound, firstStart⟩
    exact ⟨arrow, afterArrow, first, arrowResult, firstFound, firstStart⟩
  · simp only [present] at parsed
    change Reply.ok none input = .ok (some type) final at parsed
    cases parsed

/-- Lambda parsing preserves token windows when its recursive leaves do. -/
theorem lambdaExpression_preservesTokenWindow (block : Parser Block)
    (parameterWindow : Parser.PreservesTokenWindow lambdaParameter)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.PreservesTokenWindow (lambdaExpression block) := by
  unfold lambdaExpression
  apply Parser.bind_preservesTokenWindow
    (keyword_preservesTokenWindow .lamKw .expression)
  intro marker
  apply Parser.bind_preservesTokenWindow
    (delimited_preservesTokenWindow .leftParen .rightParen true
      lambdaParameter .parameter .expression parameterWindow)
  intro parameters
  apply Parser.bind_preservesTokenWindow
    optionalLambdaReturnType_preservesTokenWindow
  intro returnType
  apply Parser.bind_preservesTokenWindow blockWindow
  intro body
  exact Parser.pure_preservesTokenWindow _

theorem lambdaExpression_preservesTokensOnSuccess (block : Parser Block)
    (parameterWindow : Parser.PreservesTokenWindow lambdaParameter)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.PreservesTokensOnSuccess (lambdaExpression block) :=
  (lambdaExpression_preservesTokenWindow block parameterWindow
    blockWindow).preservesTokensOnSuccess

/-- Lambda parsing never rewinds when its body parser is monotone. -/
theorem lambdaExpression_cursorMonotoneOnSuccess (block : Parser Block)
    (blockCursor : Parser.CursorMonotoneOnSuccess block) :
    Parser.CursorMonotoneOnSuccess (lambdaExpression block) := by
  unfold lambdaExpression
  apply Parser.bind_cursorMonotoneOnSuccess
    (keyword_cursorMonotoneOnSuccess .lamKw .expression)
  intro marker
  apply Parser.bind_cursorMonotoneOnSuccess
    (delimited_cursorMonotoneOnSuccess .leftParen .rightParen true
      lambdaParameter .parameter .expression)
  intro parameters
  apply Parser.bind_cursorMonotoneOnSuccess
    optionalLambdaReturnType_cursorMonotoneOnSuccess
  intro returnType
  apply Parser.bind_cursorMonotoneOnSuccess blockCursor
  intro body
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- A lambda expression starts at its `lam` keyword token. -/
theorem lambdaExpression_startsAtCurrentTokenOnSuccess
    (block : Parser Block) :
    Parser.StartsAtCurrentTokenOnSuccess
      (lambdaExpression block) (fun expression => expression.span) := by
  unfold lambdaExpression
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (acceptToken_startsAtCurrentTokenOnSuccess (.keyword .lamKw)
      .expression (· == .keyword .lamKw))
  intro marker input expression final parsed
  rcases atomBind_ok_components parsed with
    ⟨parameters, afterParameters, _parametersResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨returnType, afterReturnType, _returnTypeResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨body, afterBody, _bodyResult, finished⟩
  cases finished
  rfl

/-- A lambda expression retains its parsed body's final endpoint. -/
theorem lambdaExpression_retainsBodyEndOnSuccess (block : Parser Block)
    {input final : State} {expression : Expr}
    (parsed : lambdaExpression block input = .ok expression final) :
    ∃ (marker : Token) (parameters : DelimitedList LambdaParameter)
      (returnType : Option TypeExpr) (body : Block),
      expression.value = .lambda marker.span parameters returnType body ∧
      expression.span.endByte = body.span.endByte := by
  unfold lambdaExpression at parsed
  rcases atomBind_ok_components parsed with
    ⟨marker, afterMarker, _markerResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨parameters, afterParameters, _parametersResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨returnType, afterReturnType, _returnTypeResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨body, afterBody, _bodyResult, finished⟩
  cases finished
  exact ⟨marker, parameters, returnType, body, rfl, rfl⟩

private theorem lambdaExpression_weakValidFor (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (blockValid : block.ValidFor (Block.ValidFor statementValid)) :
    (lambdaExpression block).ValidFor (fun _ _ => True) := by
  unfold lambdaExpression
  apply Parser.bind_validFor (keyword_validFor .lamKw .expression)
  intro marker
  apply Parser.bind_validFor
    ((delimited_validFor LambdaParameter.ValidFor .leftParen .rightParen true
      lambdaParameter .parameter .expression lambdaParameter_validFor
      lambdaParameter_preservesTokensOnSuccess).mono (fun _ _ _ => trivial))
  intro parameters
  apply Parser.bind_validFor
    (optionalLambdaReturnType_validFor.mono (fun _ _ _ => trivial))
  intro returnType
  apply Parser.bind_validFor (blockValid.mono (fun _ _ _ => trivial))
  intro body
  exact Parser.pure_validFor _ _ (fun _ => trivial)

/-- Lambda parsing retains parameters, return type, body, and outer range. -/
theorem lambdaExpression_validFor (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (blockValid : block.ValidFor (Block.ValidFor statementValid))
    (blockStarts : Parser.StartsAtCurrentTokenOnSuccess block (·.span)) :
    (lambdaExpression block).ValidFor (Expr.ValidFor statementValid) := by
  intro input inputValid
  have weak := lambdaExpression_weakValidFor block statementValid blockValid
    input inputValid
  cases parsed : lambdaExpression block input with
  | invariant error => trivial
  | reject failure rejected => rw [parsed] at weak; exact weak
  | ok expression final =>
      rw [parsed] at weak
      have stages := parsed
      unfold lambdaExpression at stages
      rcases atomBind_ok_components stages with
        ⟨marker, afterMarker, markerResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨parameters, afterParameters, parametersResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨returnType, afterReturnType, returnTypeResult, rest⟩
      rcases atomBind_ok_components rest with
        ⟨body, afterBody, bodyResult, finished⟩
      have markerReply := keyword_validFor .lamKw .expression input inputValid
      rw [markerResult] at markerReply
      have parametersContract := delimited_validFor LambdaParameter.ValidFor
        .leftParen .rightParen true lambdaParameter .parameter .expression
        lambdaParameter_validFor lambdaParameter_preservesTokensOnSuccess
      have parametersReply := parametersContract afterMarker markerReply.2.1
      rw [parametersResult] at parametersReply
      have returnTypeReply := optionalLambdaReturnType_validFor
        afterParameters parametersReply.2.1
      rw [returnTypeResult] at returnTypeReply
      have bodyReply := blockValid afterReturnType returnTypeReply.2.1
      rw [bodyResult] at bodyReply
      have markerValid : marker.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using markerReply.1
      have parametersValid : DelimitedList.ValidFor LambdaParameter.ValidFor
          input.file parameters := by
        simpa [markerReply.2.2] using parametersReply.1
      have returnTypeValid : Option.ValidFor TypeExpr.ValidFor input.file
          returnType := by
        simpa [parametersReply.2.2, markerReply.2.2] using returnTypeReply.1
      have bodyValid : Block.ValidFor statementValid input.file body := by
        simpa [returnTypeReply.2.2, parametersReply.2.2,
          markerReply.2.2] using bodyReply.1
      have markerShape := acceptToken_ok_state_shape (.keyword .lamKw)
        .expression (· == .keyword .lamKw) markerResult
      have parametersTokens := delimited_preservesTokensOnSuccess
        .leftParen .rightParen true lambdaParameter .parameter .expression
          lambdaParameter_preservesTokensOnSuccess afterMarker parameters
            afterParameters parametersResult
      have returnTypeTokens := optionalLambdaReturnType_preservesTokensOnSuccess
        afterParameters returnType afterReturnType returnTypeResult
      rcases blockStarts afterReturnType body afterBody bodyResult with
        ⟨bodyToken, bodyFound, bodyStart⟩
      have markerAt : afterReturnType.tokens[input.cursor]? = some marker := by
        simpa [returnTypeTokens, parametersTokens, markerShape.2] using
          State.getElem?_eq_some_of_peek?_eq_some markerShape.1
      have bodyAt := State.getElem?_eq_some_of_peek?_eq_some bodyFound
      have markerBeforeBody :=
        returnTypeReply.2.1.token_end_le_token_start_of_getElem?_lt
          markerAt bodyAt (by
            have parametersCursor := delimited_cursorMonotoneOnSuccess
              .leftParen .rightParen true lambdaParameter .parameter .expression
                afterMarker parameters afterParameters parametersResult
            have returnTypeCursor := optionalLambdaReturnType_cursorMonotoneOnSuccess
              afterParameters returnType afterReturnType returnTypeResult
            simp [markerShape.2] at parametersCursor
            omega)
      have ordered : marker.span.startByte ≤ body.span.endByte :=
        Nat.le_trans markerValid.2.1 (Nat.le_trans markerBeforeBody
          (by rw [bodyStart]; exact bodyValid.1.2.1))
      cases finished
      refine ⟨Expr.ValidFor.lambda
        (SourceSpan.cover_validFor markerValid bodyValid.1 ordered)
        markerValid parametersValid.1 parametersValid.2 ?_ bodyValid,
        weak.2.1, weak.2.2⟩
      intro type member
      cases returnType with
      | none => simp at member
      | some retained =>
          simp at member
          subst type
          simpa [Option.ValidFor] using returnTypeValid

/-- Literal atoms consume their literal token. -/
theorem literalExpression_cursor_lt_onSuccess {input next : State}
    {expression : Expr}
    (parsed : literalExpression input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold literalExpression at parsed
  rcases atomBind_ok_components parsed with
    ⟨literal, afterLiteral, literalResult, finished⟩
  cases finished
  exact coreLiteral_cursor_lt_onSuccess literalResult

/-- Identifier atoms consume their name token. -/
theorem identifierExpression_cursor_lt_onSuccess {input next : State}
    {expression : Expr}
    (parsed : identifierExpression input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold identifierExpression at parsed
  rcases atomBind_ok_components parsed with
    ⟨name, afterName, nameResult, finished⟩
  cases finished
  exact expressionName_cursor_lt_onSuccess nameResult

/-- Proxy atoms consume `@` before parsing their type. -/
theorem proxyExpression_cursor_lt_onSuccess {input next : State}
    {expression : Expr}
    (parsed : proxyExpression input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold proxyExpression at parsed
  rcases atomBind_ok_components parsed with
    ⟨marker, afterMarker, markerResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨type, afterType, typeResult, finished⟩
  cases finished
  exact Nat.lt_of_lt_of_le
    (acceptToken_cursor_lt_onSuccess (.symbol .at) .expression
      (· == .symbol .at) markerResult)
    (typeExpr_cursorMonotoneOnSuccess afterMarker type next typeResult)

/-- Leading-dot atoms consume their dot before all optional arguments. -/
theorem dotConstructor_cursor_lt_onSuccess (nested : Parser Expr)
    {input next : State} {expression : Expr}
    (parsed : dotConstructor nested input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold dotConstructor at parsed
  rcases atomBind_ok_components parsed with
    ⟨dot, afterDot, dotResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨name, afterName, nameResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨arguments, afterArguments, argumentsResult, finished⟩
  cases finished
  exact Nat.lt_of_lt_of_le
    (acceptToken_cursor_lt_onSuccess (.symbol .dot) .expression
      (· == .symbol .dot) dotResult)
    (Nat.le_trans (expressionName_cursorMonotoneOnSuccess afterDot name
      afterName nameResult)
      (optionalDotConstructorArguments_cursorMonotoneOnSuccess nested
        afterName arguments next argumentsResult))

/-- Parenthesized atoms consume their opening parenthesis. -/
theorem parenthesized_cursor_lt_onSuccess (nested : Parser Expr)
    (nestedMonotone : Parser.CursorMonotoneOnSuccess nested)
    {input next : State} {expression : Expr}
    (parsed : parenthesized nested input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold parenthesized at parsed
  cases openingResult : symbol .leftParen .expression input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening afterOpening =>
      simp only [openingResult] at parsed
      have openingStrict := acceptToken_cursor_lt_onSuccess
        (.symbol .leftParen) .expression (· == .symbol .leftParen)
          openingResult
      split at parsed
      · exact Nat.lt_of_lt_of_le openingStrict
          (closeTuple_cursorMonotoneOnSuccess opening []
            afterOpening expression next parsed)
      · cases nestedResult : nested afterOpening with
        | invariant error => simp [nestedResult] at parsed
        | reject failure rejected => simp [nestedResult] at parsed
        | ok first afterFirst =>
            simp only [nestedResult] at parsed
            have firstMonotone := nestedMonotone afterOpening first afterFirst
              nestedResult
            split at parsed
            · contradiction
            · split at parsed
              · exact Nat.lt_of_lt_of_le openingStrict
                  (Nat.le_trans firstMonotone
                    (tupleTail_cursorMonotoneOnSuccess nested nestedMonotone
                      opening (afterFirst.remainingCount + 1) [first]
                        afterFirst expression next parsed))
              · exact Nat.lt_of_lt_of_le openingStrict
                  (Nat.le_trans firstMonotone
                    (closeTuple_cursorMonotoneOnSuccess opening [first]
                      afterFirst expression next parsed))

/-- Array atoms consume their complete bracketed list. -/
theorem arrayLiteral_cursor_lt_onSuccess (nested : Parser Expr)
    {input next : State} {expression : Expr}
    (parsed : arrayLiteral nested input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold arrayLiteral at parsed
  rcases atomBind_ok_components parsed with
    ⟨values, afterValues, valuesResult, finished⟩
  cases finished
  exact delimitedWithPolicy_cursor_lt_onSuccess .leftBracket .rightBracket
    true false nested .expression .expression valuesResult

/-- Lambda atoms consume `lam` before their remaining syntax. -/
theorem lambdaExpression_cursor_lt_onSuccess (block : Parser Block)
    (blockCursor : Parser.CursorMonotoneOnSuccess block)
    {input next : State} {expression : Expr}
    (parsed : lambdaExpression block input = .ok expression next) :
    input.cursor < next.cursor := by
  unfold lambdaExpression at parsed
  rcases atomBind_ok_components parsed with
    ⟨marker, afterMarker, markerResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨parameters, afterParameters, parametersResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨returnType, afterReturnType, returnTypeResult, rest⟩
  rcases atomBind_ok_components rest with
    ⟨body, afterBody, bodyResult, finished⟩
  cases finished
  exact Nat.lt_of_lt_of_le
    (acceptToken_cursor_lt_onSuccess (.keyword .lamKw) .expression
      (· == .keyword .lamKw) markerResult)
    (Nat.le_trans (delimited_cursorMonotoneOnSuccess .leftParen .rightParen
      true lambdaParameter .parameter .expression afterMarker parameters
        afterParameters parametersResult)
      (Nat.le_trans (optionalLambdaReturnType_cursorMonotoneOnSuccess
        afterParameters returnType afterReturnType returnTypeResult)
        (blockCursor afterReturnType body next bodyResult)))

/-- The array guard keeps its state, or rejects in place. -/
theorem arrayTypeGuard_ok {type : TypeExpr} {input next : State} {value : Unit}
    (result : arrayTypeGuard type input = .ok value next) :
    type.isArray = true ∧ next = input := by
  unfold arrayTypeGuard at result
  split at result
  next isArray =>
    cases result
    exact ⟨isArray, rfl⟩
  next =>
    unfold rejectAt at result
    contradiction

theorem arrayTypeGuard_validFor (type : TypeExpr) :
    (arrayTypeGuard type).ValidFor (fun _ _ => True) := by
  intro input inputValid
  unfold arrayTypeGuard
  split
  · exact ⟨trivial, inputValid, rfl⟩
  · unfold rejectAt Reply.ValidFor
    exact ⟨inputValid.currentSpan_validFor, inputValid, rfl⟩

theorem arrayTypeGuard_preservesTokenWindow (type : TypeExpr) :
    Parser.PreservesTokenWindow (arrayTypeGuard type) := by
  intro input
  unfold arrayTypeGuard
  split
  · exact ⟨rfl, rfl⟩
  · exact rejectAt_preservesTokenWindow input _ _

theorem arrayTypeGuard_cursorMonotoneOnSuccess (type : TypeExpr) :
    Parser.CursorMonotoneOnSuccess (arrayTypeGuard type) := by
  intro input value next result
  rw [(arrayTypeGuard_ok result).2]
  exact Nat.le_refl _

/-- The head of `new T[](n)` keeps the provenance of its `new` and its type. -/
theorem newArrayHead_validFor :
    newArrayHead.ValidFor (fun file head =>
      head.1.span.ValidFor file ∧ TypeExpr.ValidFor file head.2) := by
  have weak : newArrayHead.ValidFor (fun _ _ => True) := by
    unfold newArrayHead
    apply Parser.bind_validFor (contextual_validFor .new .expression)
    intro keyword
    apply Parser.bind_validFor typeExpr_validFor
    intro type
    apply Parser.bind_validFor (arrayTypeGuard_validFor type)
    intro _
    apply Parser.bind_validFor (symbol_validFor .leftParen .expression)
    intro _
    exact Parser.pure_validFor _ (fun _ _ => True) (fun _ => trivial)
  intro input inputValid
  have weakResult := weak input inputValid
  cases parsed : newArrayHead input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [parsed] at weakResult
      exact weakResult
  | ok head final =>
      rw [parsed] at weakResult
      have stages := parsed
      unfold newArrayHead at stages
      rcases atomBind_ok_components stages with
        ⟨keyword, afterKeyword, keywordResult, rest⟩
      rcases atomBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
      rcases atomBind_ok_components rest with ⟨_, afterGuard, _, rest⟩
      rcases atomBind_ok_components rest with ⟨_, afterOpening, _, finished⟩
      cases finished
      have keywordContract := contextual_validFor .new .expression input inputValid
      rw [keywordResult] at keywordContract
      have typeContract := typeExpr_validFor afterKeyword keywordContract.2.1
      rw [typeResult] at typeContract
      refine ⟨⟨?_, ?_⟩, weakResult.2.1, weakResult.2.2⟩
      · simpa only [Located.ValidFor] using keywordContract.1
      · simpa [keywordContract.2.2] using typeContract.1

theorem newArrayHead_preservesTokenWindow :
    Parser.PreservesTokenWindow newArrayHead := by
  unfold newArrayHead
  apply Parser.bind_preservesTokenWindow (contextual_preservesTokenWindow .new .expression)
  intro keyword
  apply Parser.bind_preservesTokenWindow typeExpr_preservesTokenWindow
  intro type
  apply Parser.bind_preservesTokenWindow (arrayTypeGuard_preservesTokenWindow type)
  intro _
  apply Parser.bind_preservesTokenWindow (symbol_preservesTokenWindow .leftParen .expression)
  intro _
  exact Parser.pure_preservesTokenWindow _

theorem newArrayHead_cursorMonotoneOnSuccess :
    Parser.CursorMonotoneOnSuccess newArrayHead := by
  unfold newArrayHead
  apply Parser.bind_cursorMonotoneOnSuccess (contextual_cursorMonotoneOnSuccess .new .expression)
  intro keyword
  apply Parser.bind_cursorMonotoneOnSuccess typeExpr_cursorMonotoneOnSuccess
  intro type
  apply Parser.bind_cursorMonotoneOnSuccess (arrayTypeGuard_cursorMonotoneOnSuccess type)
  intro _
  apply Parser.bind_cursorMonotoneOnSuccess (symbol_cursorMonotoneOnSuccess .leftParen .expression)
  intro _
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- The head starts at its current `new`. -/
theorem newArrayHead_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess newArrayHead (·.1.span) := by
  unfold newArrayHead
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (contextual_startsAtCurrentTokenOnSuccess .new .expression)
  intro keyword input head final parsed
  rcases atomBind_ok_components parsed with ⟨type, afterType, _, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterGuard, _, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterOpening, _, finished⟩
  cases finished
  rfl

theorem newArrayHead_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess newArrayHead :=
  newArrayHead_preservesTokenWindow.preservesTokensOnSuccess

/-- The head consumes its `new`, so it always advances. -/
theorem newArrayHead_cursor_lt_onSuccess {input next : State} {head : Token × TypeExpr}
    (parsed : newArrayHead input = .ok head next) :
    input.cursor < next.cursor := by
  unfold newArrayHead at parsed
  rcases atomBind_ok_components parsed with ⟨keyword, afterKeyword, keywordResult, rest⟩
  rcases atomBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterGuard, guardResult, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterOpening, openingResult, finished⟩
  have keywordLt := acceptToken_cursor_lt_onSuccess (.contextual .new) .expression
    (·.isContextual .new) keywordResult
  have typeLe := typeExpr_cursorMonotoneOnSuccess _ _ _ typeResult
  have openingLe := symbol_cursorMonotoneOnSuccess .leftParen .expression _ _ _ openingResult
  rw [(arrayTypeGuard_ok guardResult).2] at openingLe
  cases finished
  omega

/-- A successful head took the `new` at the current cursor. -/
theorem newArrayHead_keywordAt {input next : State} {head : Token × TypeExpr}
    (parsed : newArrayHead input = .ok head next) :
    DeclarativeGrammar.TokenAt input.tokens input.window.endIndex input.cursor
      { span := head.1.span, value := .identifier ContextualKeyword.new.spelling } := by
  unfold newArrayHead at parsed
  rcases atomBind_ok_components parsed with ⟨keyword, afterKeyword, keywordResult, rest⟩
  rcases atomBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterGuard, guardResult, rest⟩
  rcases atomBind_ok_components rest with ⟨_, afterOpening, openingResult, finished⟩
  cases finished
  exact (contextual_ok_tokenAt .new .expression keywordResult).1

theorem newArrayTail_preservesTokenWindow (nested : Parser Expr)
    (nestedWindow : Parser.PreservesTokenWindow nested) (keyword : Token) (type : TypeExpr) :
    Parser.PreservesTokenWindow (newArrayTail nested keyword type) := by
  unfold newArrayTail
  apply Parser.bind_preservesTokenWindow nestedWindow
  intro length
  apply Parser.bind_preservesTokenWindow (symbol_preservesTokenWindow .rightParen .expression)
  intro closing
  exact Parser.pure_preservesTokenWindow _

theorem newArrayTail_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) (keyword : Token) (type : TypeExpr) :
    Parser.CursorMonotoneOnSuccess (newArrayTail nested keyword type) := by
  unfold newArrayTail
  apply Parser.bind_cursorMonotoneOnSuccess nestedCursor
  intro length
  apply Parser.bind_cursorMonotoneOnSuccess (symbol_cursorMonotoneOnSuccess .rightParen .expression)
  intro closing
  exact Parser.pure_cursorMonotoneOnSuccess _

private theorem newArrayTail_weakValidFor (nested : Parser Expr)
    (nestedValid : nested.ValidFor (fun _ _ => True)) (keyword : Token) (type : TypeExpr) :
    (newArrayTail nested keyword type).ValidFor (fun _ _ => True) := by
  unfold newArrayTail
  apply Parser.bind_validFor nestedValid
  intro length
  apply Parser.bind_validFor (symbol_validFor .rightParen .expression)
  intro closing
  exact Parser.pure_validFor _ (fun _ _ => True) (fun _ => trivial)

/-- A name atom keeps every ordinary token window. -/
theorem nameAtom_preservesTokenWindow (nested : Parser Expr)
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (nameAtom nested) := by
  intro input
  have headWindow := newArrayHead_preservesTokenWindow input
  unfold nameAtom
  cases headResult : newArrayHead input with
  | invariant error => trivial
  | reject failure rejected => exact identifierExpression_preservesTokenWindow input
  | ok head afterOpening =>
      rcases head with ⟨keyword, type⟩
      rw [headResult] at headWindow
      exact (newArrayTail_preservesTokenWindow nested nestedWindow keyword type
        afterOpening).trans headWindow

theorem nameAtom_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokensOnSuccess (nameAtom nested) :=
  (nameAtom_preservesTokenWindow nested nestedWindow).preservesTokensOnSuccess

/-- A name atom consumes its first token. -/
theorem nameAtom_cursor_lt_onSuccess (nested : Parser Expr)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    {input next : State} {value : Expr}
    (parsed : nameAtom nested input = .ok value next) :
    input.cursor < next.cursor := by
  unfold nameAtom at parsed
  cases headResult : newArrayHead input with
  | invariant error => simp only [headResult] at parsed <;> cases parsed
  | reject failure rejected =>
      simp only [headResult] at parsed
      exact identifierExpression_cursor_lt_onSuccess parsed
  | ok head afterOpening =>
      rcases head with ⟨keyword, type⟩
      simp only [headResult] at parsed
      exact Nat.lt_of_lt_of_le (newArrayHead_cursor_lt_onSuccess headResult)
        (newArrayTail_cursorMonotoneOnSuccess nested nestedCursor keyword type _ _ _ parsed)

theorem nameAtom_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    Parser.CursorMonotoneOnSuccess (nameAtom nested) :=
  fun _ _ _ parsed => Nat.le_of_lt (nameAtom_cursor_lt_onSuccess nested nestedCursor parsed)

/-- A name atom starts at its first token. -/
theorem nameAtom_startsAtCurrentTokenOnSuccess (nested : Parser Expr) :
    Parser.StartsAtCurrentTokenOnSuccess (nameAtom nested) (·.span) := by
  intro input value next parsed
  unfold nameAtom at parsed
  cases headResult : newArrayHead input with
  | invariant error => simp only [headResult] at parsed <;> cases parsed
  | reject failure rejected =>
      simp only [headResult] at parsed
      exact identifierExpression_startsAtCurrentTokenOnSuccess input value next parsed
  | ok head afterOpening =>
      rcases head with ⟨keyword, type⟩
      simp only [headResult] at parsed
      unfold newArrayTail at parsed
      rcases atomBind_ok_components parsed with ⟨length, afterLength, lengthResult, rest⟩
      rcases atomBind_ok_components rest with ⟨closing, afterClosing, closingResult, finished⟩
      cases finished
      exact newArrayHead_startsAtCurrentTokenOnSuccess input (keyword, type) afterOpening
        headResult

/-- A name atom keeps the provenance of its `new`, type, length and cover, or
of its identifier. -/
theorem nameAtom_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedTokens : Parser.PreservesTokensOnSuccess nested)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    (nameAtom nested).ValidFor (Expr.ValidFor statementValid) := by
  intro input inputValid
  have headReply := newArrayHead_validFor input inputValid
  unfold nameAtom
  cases headResult : newArrayHead input with
  | invariant error => trivial
  | reject failure rejected => exact identifierExpression_validFor statementValid input inputValid
  | ok head afterOpening =>
      rcases head with ⟨keyword, type⟩
      show (newArrayTail nested keyword type afterOpening).ValidFor input
        (Expr.ValidFor statementValid)
      rw [headResult] at headReply
      rcases headReply with ⟨⟨keywordValid, typeValid⟩, openingValid, openingFile⟩
      have weak := newArrayTail_weakValidFor nested
        (fun state stateValid => (nestedValid state stateValid).mono fun _ _ _ => trivial)
        keyword type afterOpening openingValid
      cases tailResult : newArrayTail nested keyword type afterOpening with
      | invariant error => trivial
      | reject failure rejected =>
          rw [tailResult] at weak
          exact weak.of_file_eq openingFile
      | ok expression final =>
          rw [tailResult] at weak
          have stages := tailResult
          unfold newArrayTail at stages
          rcases atomBind_ok_components stages with ⟨length, afterLength, lengthResult, rest⟩
          rcases atomBind_ok_components rest with
            ⟨closing, afterClosing, closingResult, finished⟩
          cases finished
          have lengthReply := nestedValid afterOpening openingValid
          rw [lengthResult] at lengthReply
          have closingReply := symbol_validFor .rightParen .expression afterLength
            lengthReply.2.1
          rw [closingResult] at closingReply
          have closingSpanValid : closing.span.ValidFor input.file := by
            simpa only [Located.ValidFor, lengthReply.2.2, openingFile] using closingReply.1
          have lengthValidInput : Expr.ValidFor statementValid input.file length := by
            simpa [openingFile] using lengthReply.1
          have tokensEq : afterLength.tokens = input.tokens :=
            (nestedTokens afterOpening length afterLength lengthResult).trans
              (newArrayHead_preservesTokensOnSuccess input (keyword, type) afterOpening
                headResult)
          have closingAt := (symbol_ok_tokenAt .rightParen .expression closingResult).1.2
          rw [tokensEq] at closingAt
          have before : input.cursor < afterLength.cursor :=
            Nat.lt_of_lt_of_le (newArrayHead_cursor_lt_onSuccess headResult)
              (nestedCursor afterOpening length afterLength lengthResult)
          have ordered := inputValid.token_end_le_token_start_of_getElem?_lt
            (newArrayHead_keywordAt headResult).2 closingAt before
          have outerValid :
              (SourceSpan.cover keyword.span closing.span).ValidFor input.file :=
            SourceSpan.cover_validFor keywordValid closingSpanValid
              (Nat.le_trans keywordValid.2.1 (Nat.le_trans ordered closingSpanValid.2.1))
          exact ⟨Expr.ValidFor.newArray outerValid keywordValid typeValid lengthValidInput,
            weak.2.1, weak.2.2.trans openingFile⟩

/-- Atom dispatch preserves recursive source provenance in every branch. -/
theorem expressionAtomCore_validFor
    (nested : Parser Expr) (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedTokens : Parser.PreservesTokensOnSuccess nested)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    (blockValid : block.ValidFor (Block.ValidFor statementValid))
    (blockStarts : Parser.StartsAtCurrentTokenOnSuccess block (·.span)) :
    (expressionAtomCore nested block).ValidFor
      (Expr.ValidFor statementValid) := by
  intro input inputValid
  unfold expressionAtomCore
  split
  · exact literalExpression_validFor statementValid input inputValid
  · split
    · exact nameAtom_validFor nested statementValid nestedValid nestedTokens nestedCursor
        input inputValid
    · split
      · exact dotConstructor_validFor nested statementValid nestedValid
          nestedTokens input inputValid
      · split
        · exact proxyExpression_validFor statementValid input inputValid
        · split
          · exact parenthesized_validFor nested statementValid nestedValid
              nestedTokens input inputValid
          · split
            · exact arrayLiteral_validFor nested statementValid nestedValid
                nestedTokens input inputValid
            · split
              · exact lambdaExpression_validFor block statementValid
                  blockValid blockStarts input inputValid
              · unfold rejectAt Reply.ValidFor
                exact ⟨inputValid.currentSpan_validFor, inputValid, rfl⟩

/-- Atom dispatch preserves token windows when its recursive leaves do. -/
theorem expressionAtomCore_preservesTokenWindow
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.PreservesTokenWindow (expressionAtomCore nested block) := by
  intro input
  unfold expressionAtomCore
  split
  · exact literalExpression_preservesTokenWindow input
  · split
    · exact nameAtom_preservesTokenWindow nested nestedWindow input
    · split
      · exact dotConstructor_preservesTokenWindow nested nestedWindow input
      · split
        · exact proxyExpression_preservesTokenWindow input
        · split
          · exact parenthesized_preservesTokenWindow nested nestedWindow input
          · split
            · exact arrayLiteral_preservesTokenWindow nested nestedWindow input
            · split
              · exact lambdaExpression_preservesTokenWindow block
                  lambdaParameter_preservesTokenWindow blockWindow input
              · exact rejectAt_preservesTokenWindow input _ _

/-- Successful atom dispatch never rewinds recursive leaves. -/
theorem expressionAtomCore_cursorMonotoneOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    (blockCursor : Parser.CursorMonotoneOnSuccess block) :
    Parser.CursorMonotoneOnSuccess (expressionAtomCore nested block) := by
  intro input value next result
  unfold expressionAtomCore at result
  split at result
  · exact literalExpression_cursorMonotoneOnSuccess input value next result
  · split at result
    · exact nameAtom_cursorMonotoneOnSuccess nested nestedCursor input value next result
    · split at result
      · exact dotConstructor_cursorMonotoneOnSuccess nested
          input value next result
      · split at result
        · exact proxyExpression_cursorMonotoneOnSuccess input value next result
        · split at result
          · exact parenthesized_cursorMonotoneOnSuccess nested nestedCursor
              input value next result
          · split at result
            · exact arrayLiteral_cursorMonotoneOnSuccess nested
                input value next result
            · split at result
              · exact lambdaExpression_cursorMonotoneOnSuccess block blockCursor
                  input value next result
              · simp [rejectAt] at result

/-- Every successful dispatched atom consumes at least one token. -/
theorem expressionAtomCore_cursor_lt_onSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedMonotone : Parser.CursorMonotoneOnSuccess nested)
    (blockCursor : Parser.CursorMonotoneOnSuccess block)
    {input next : State} {value : Expr}
    (parsed : expressionAtomCore nested block input = .ok value next) :
    input.cursor < next.cursor := by
  unfold expressionAtomCore at parsed
  split at parsed
  · exact literalExpression_cursor_lt_onSuccess parsed
  · split at parsed
    · exact nameAtom_cursor_lt_onSuccess nested nestedMonotone parsed
    · split at parsed
      · exact dotConstructor_cursor_lt_onSuccess nested parsed
      · split at parsed
        · exact proxyExpression_cursor_lt_onSuccess parsed
        · split at parsed
          · exact parenthesized_cursor_lt_onSuccess nested nestedMonotone parsed
          · split at parsed
            · exact arrayLiteral_cursor_lt_onSuccess nested parsed
            · split at parsed
              · exact lambdaExpression_cursor_lt_onSuccess block blockCursor
                  parsed
              · simp [rejectAt] at parsed

/-- Every successful atom branch starts at the dispatch input token. -/
theorem expressionAtomCore_startsAtCurrentTokenOnSuccess
    (nested : Parser Expr) (block : Parser Block) :
    Parser.StartsAtCurrentTokenOnSuccess
      (expressionAtomCore nested block) (·.span) := by
  intro input value next result
  unfold expressionAtomCore at result
  split at result
  · exact literalExpression_startsAtCurrentTokenOnSuccess input value next result
  · split at result
    · exact nameAtom_startsAtCurrentTokenOnSuccess nested input value next result
    · split at result
      · exact dotConstructor_startsAtCurrentTokenOnSuccess nested
          input value next result
      · split at result
        · exact proxyExpression_startsAtCurrentTokenOnSuccess
            input value next result
        · split at result
          · exact parenthesized_startsAtCurrentTokenOnSuccess nested
              input value next result
          · split at result
            · exact arrayLiteral_startsAtCurrentTokenOnSuccess nested
                input value next result
            · split at result
              · exact lambdaExpression_startsAtCurrentTokenOnSuccess block
                  input value next result
              · simp [rejectAt] at result

/-- Finishing atom recovery retains one source-valid error expression. -/
theorem finishRecoveredAtom_validFor
    (statementValid : SourceFile → Statement → Prop)
    (first last : SourceSpan) (state : State)
    (stateValid : state.ValidFor)
    (firstValid : first.ValidFor state.file)
    (lastValid : last.ValidFor state.file)
    (ordered : first.startByte ≤ last.endByte) :
    (finishRecoveredAtom first last state).ValidFor state
      (Expr.ValidFor statementValid) := by
  have spanValid := SourceSpan.cover_validFor firstValid lastValid ordered
  unfold finishRecoveredAtom Reply.ValidFor
  exact ⟨.error spanValid, stateValid.emit_validFor _ spanValid, rfl⟩

/-- Fuel-bounded atom recovery preserves source provenance. -/
theorem recoverAtomAux_validFor
    (statementValid : SourceFile → Statement → Prop)
    (first : SourceSpan) : ∀ fuel last state lastIndex lastToken,
      state.ValidFor → first.ValidFor state.file →
      last.ValidFor state.file → first.startByte ≤ last.endByte →
      state.tokens[lastIndex]? = some lastToken → lastToken.span = last →
      lastIndex < state.cursor →
      (recoverAtomAux first last fuel state).ValidFor state
        (Expr.ValidFor statementValid) := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel inductionHypothesis =>
      intro last state lastIndex lastToken stateValid firstValid lastValid
        ordered lastFound lastSpan lastBefore
      unfold recoverAtomAux
      split
      · exact finishRecoveredAtom_validFor statementValid first last state
          stateValid firstValid lastValid ordered
      · cases advanced : state.advance? with
        | none =>
            exact finishRecoveredAtom_validFor statementValid first last state
              stateValid firstValid lastValid ordered
        | some pair =>
            rcases pair with ⟨token, next⟩
            have shape := advance?_state_shape advanced
            have nextValid := stateValid.advance?_validFor advanced
            have tokenValid := stateValid.peek?_span_validFor shape.1
            have currentFound :=
              State.getElem?_eq_some_of_peek?_eq_some shape.1
            have lastBeforeCurrent :=
              stateValid.token_end_le_token_start_of_getElem?_lt lastFound
                currentFound lastBefore
            exact (inductionHypothesis token.span next state.cursor token
              nextValid (by simpa [shape.2] using firstValid)
              (by simpa [shape.2] using tokenValid)
              (Nat.le_trans ordered (Nat.le_trans
                (by simpa [lastSpan] using lastBeforeCurrent)
                tokenValid.2.1))
              (by simpa [shape.2] using currentFound) rfl
              (by simp [shape.2])).of_file_eq (by simp [shape.2])

/-- Complete atom recovery preserves source provenance. -/
theorem recoverAtom_validFor
    (statementValid : SourceFile → Statement → Prop) :
    Parser.ValidFor recoverAtom (Expr.ValidFor statementValid) := by
  intro input inputValid
  unfold recoverAtom
  cases advanced : input.advance? with
  | none =>
      unfold rejectAt Reply.ValidFor
      exact ⟨inputValid.currentSpan_validFor, inputValid, rfl⟩
  | some pair =>
      rcases pair with ⟨token, next⟩
      have shape := advance?_state_shape advanced
      have nextValid := inputValid.advance?_validFor advanced
      have tokenValid := inputValid.peek?_span_validFor shape.1
      have currentFound := State.getElem?_eq_some_of_peek?_eq_some shape.1
      exact (recoverAtomAux_validFor statementValid token.span
        (next.remainingCount + 1) token.span next input.cursor token nextValid
        (by simpa [shape.2] using tokenValid)
        (by simpa [shape.2] using tokenValid) tokenValid.2.1
        (by simpa [shape.2] using currentFound) rfl
        (by simp [shape.2])).of_file_eq (by simp [shape.2])

/-- Fuel-bounded atom recovery preserves every ordinary token window. -/
theorem recoverAtomAux_preservesTokenWindow (first last : SourceSpan)
    (fuel : Nat) :
    Parser.PreservesTokenWindow (recoverAtomAux first last fuel) := by
  intro input
  induction fuel generalizing last input with
  | zero => trivial
  | succ fuel inductionHypothesis =>
      unfold recoverAtomAux
      split
      · unfold finishRecoveredAtom Reply.PreservesTokenWindow State.emit
        exact ⟨rfl, rfl⟩
      · cases advanced : input.advance? with
        | none =>
            unfold finishRecoveredAtom Reply.PreservesTokenWindow State.emit
            exact ⟨rfl, rfl⟩
        | some pair =>
            rcases pair with ⟨token, afterToken⟩
            exact (inductionHypothesis token.span afterToken).trans (by
              simp [(advance?_state_shape advanced).2])

/-- Successful fuel-bounded recovery records cursor and first-token shape. -/
theorem recoverAtomAux_ok_state_shape (first last : SourceSpan) :
    ∀ fuel, ∀ {input final : State} {value : Expr},
      recoverAtomAux first last fuel input = .ok value final →
      input.cursor ≤ final.cursor ∧
        first.startByte = value.span.startByte := by
  intro fuel
  induction fuel generalizing last with
  | zero => simp [recoverAtomAux]
  | succ fuel inductionHypothesis =>
      intro input final value parsed
      unfold recoverAtomAux at parsed
      split at parsed
      · unfold finishRecoveredAtom at parsed
        cases parsed
        exact ⟨Nat.le_refl _, rfl⟩
      · cases advanced : input.advance? with
        | none =>
            simp only [advanced] at parsed
            unfold finishRecoveredAtom at parsed
            cases parsed
            exact ⟨Nat.le_refl _, rfl⟩
        | some pair =>
            rcases pair with ⟨token, afterToken⟩
            simp only [advanced] at parsed
            have recursive := inductionHypothesis token.span parsed
            exact ⟨Nat.le_trans (by
              simp [(advance?_state_shape advanced).2]) recursive.1,
              recursive.2⟩

/-- Complete atom recovery preserves the ordinary token window. -/
theorem recoverAtom_preservesTokenWindow :
    Parser.PreservesTokenWindow recoverAtom := by
  intro input
  unfold recoverAtom
  cases advanced : input.advance? with
  | none => exact rejectAt_preservesTokenWindow input _ _
  | some pair =>
      rcases pair with ⟨token, afterToken⟩
      exact (recoverAtomAux_preservesTokenWindow token.span token.span
        (afterToken.remainingCount + 1) afterToken).trans (by
          simp [(advance?_state_shape advanced).2])

/-- Complete recovery is cursor-monotone and begins at its consumed token. -/
theorem recoverAtom_ok_state_shape {input final : State} {value : Expr}
    (parsed : recoverAtom input = .ok value final) :
    input.cursor ≤ final.cursor ∧
      ∃ token, input.peek? = some token ∧
        token.span.startByte = value.span.startByte := by
  unfold recoverAtom at parsed
  cases advanced : input.advance? with
  | none => simp [advanced, rejectAt] at parsed
  | some pair =>
      rcases pair with ⟨token, afterToken⟩
      simp only [advanced] at parsed
      have recovered := recoverAtomAux_ok_state_shape token.span token.span
        (afterToken.remainingCount + 1) parsed
      exact ⟨Nat.le_trans (by simp [(advance?_state_shape advanced).2])
        recovered.1, token, (advance?_state_shape advanced).1, recovered.2⟩

/-- Successful recovery strictly consumes its first malformed token. -/
theorem recoverAtom_cursor_lt_onSuccess {input final : State} {value : Expr}
    (parsed : recoverAtom input = .ok value final) :
    input.cursor < final.cursor := by
  unfold recoverAtom at parsed
  cases advanced : input.advance? with
  | none => simp [advanced, rejectAt] at parsed
  | some pair =>
      rcases pair with ⟨token, afterToken⟩
      simp only [advanced] at parsed
      exact Nat.lt_of_lt_of_le (by simp [(advance?_state_shape advanced).2])
        (recoverAtomAux_ok_state_shape token.span token.span
          (afterToken.remainingCount + 1) parsed).1

/-- Public atom parsing preserves token windows through dispatch and recovery. -/
theorem expressionAtom_preservesTokenWindow
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.PreservesTokenWindow (expressionAtom nested block) := by
  intro input
  unfold expressionAtom
  have coreShape := expressionAtomCore_preservesTokenWindow nested block
    nestedWindow blockWindow input
  cases coreResult : expressionAtomCore nested block input with
  | ok value next => rw [coreResult] at coreShape; exact coreShape
  | invariant error => trivial
  | reject failure failedState =>
      rw [coreResult] at coreShape
      let rewound : State := { failedState with cursor := input.cursor }
      have failedShape : failedState.tokens = input.tokens ∧
          failedState.window = input.window := by
        simpa only [Reply.PreservesTokenWindow] using coreShape
      have rewoundShape : rewound.tokens = input.tokens ∧
          rewound.window = input.window := by simpa [rewound] using failedShape
      change Reply.PreservesTokenWindow
        (if isAtomBoundary rewound then Reply.reject failure rewound
        else recoverAtom (rewound.emit failure.toDiagnostic)) input
      split
      · exact rewoundShape
      · exact (recoverAtom_preservesTokenWindow
          (rewound.emit failure.toDiagnostic)).trans (by
            simpa [State.emit] using rewoundShape)

theorem expressionAtom_preservesTokensOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.PreservesTokensOnSuccess (expressionAtom nested block) :=
  (expressionAtom_preservesTokenWindow nested block nestedWindow
    blockWindow).preservesTokensOnSuccess

/-- Public atom parsing preserves recursive source provenance through recovery. -/
theorem expressionAtom_validFor
    (nested : Parser Expr) (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    (blockValid : block.ValidFor (Block.ValidFor statementValid))
    (blockStarts : Parser.StartsAtCurrentTokenOnSuccess block (·.span))
    (blockWindow : Parser.PreservesTokenWindow block) :
    (expressionAtom nested block).ValidFor (Expr.ValidFor statementValid) := by
  intro input inputValid
  unfold expressionAtom
  have coreValid := expressionAtomCore_validFor nested block statementValid
    nestedValid nestedWindow.preservesTokensOnSuccess nestedCursor blockValid blockStarts
      input inputValid
  cases coreResult : expressionAtomCore nested block input with
  | ok value next => rw [coreResult] at coreValid; exact coreValid
  | invariant error => trivial
  | reject failure failedState =>
      rw [coreResult] at coreValid
      have coreShape := expressionAtomCore_preservesTokenWindow nested block
        nestedWindow blockWindow input
      rw [coreResult] at coreShape
      let rewound : State := { failedState with cursor := input.cursor }
      have rewoundValid : rewound.ValidFor := {
        tokens := coreValid.2.1.tokens
        cursor_le_endIndex := by
          simpa [rewound, coreShape.2] using inputValid.cursor_le_endIndex
        endIndex_le_size := coreValid.2.1.endIndex_le_size
        endByte_le_source := coreValid.2.1.endByte_le_source
        endByte_boundary := coreValid.2.1.endByte_boundary
        diagnosticsRev := coreValid.2.1.diagnosticsRev
      }
      have rewoundFile : rewound.file = input.file := by
        simpa [rewound] using coreValid.2.2
      have failureValid : failure.span.ValidFor rewound.file := by
        simpa [rewound, coreValid.2.2] using coreValid.1
      change (if isAtomBoundary rewound then Reply.reject failure rewound
        else recoverAtom (rewound.emit failure.toDiagnostic)).ValidFor input
          (Expr.ValidFor statementValid)
      split
      · exact ⟨coreValid.1, rewoundValid, rewoundFile⟩
      · have emittedValid := rewoundValid.emit_validFor failure.toDiagnostic
          (failure.toDiagnostic_span_validFor failureValid)
        exact (recoverAtom_validFor statementValid
          (rewound.emit failure.toDiagnostic) emittedValid).of_file_eq
            (by simpa [State.emit] using rewoundFile)

/-- Public atom successes never rewind through either parsing path. -/
theorem expressionAtom_cursorMonotoneOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    (blockCursor : Parser.CursorMonotoneOnSuccess block) :
    Parser.CursorMonotoneOnSuccess (expressionAtom nested block) := by
  intro input value next result
  unfold expressionAtom at result
  cases coreResult : expressionAtomCore nested block input with
  | invariant error => simp [coreResult] at result
  | ok coreValue afterCore =>
      simp only [coreResult] at result
      have monotone := expressionAtomCore_cursorMonotoneOnSuccess nested block
        nestedCursor blockCursor input coreValue afterCore coreResult
      cases result
      exact monotone
  | reject failure failedState =>
      simp only [coreResult] at result
      let rewound : State := { failedState with cursor := input.cursor }
      change (if isAtomBoundary rewound then Reply.reject failure rewound
        else recoverAtom (rewound.emit failure.toDiagnostic)) =
          .ok value next at result
      split at result
      · contradiction
      · exact (by simpa [rewound, State.emit] using
          (recoverAtom_ok_state_shape result).1)

/-- Every successful public atom parse consumes at least one token. -/
theorem expressionAtom_cursor_lt_onSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedMonotone : Parser.CursorMonotoneOnSuccess nested)
    (blockCursor : Parser.CursorMonotoneOnSuccess block)
    {input next : State} {value : Expr}
    (parsed : expressionAtom nested block input = .ok value next) :
    input.cursor < next.cursor := by
  unfold expressionAtom at parsed
  cases coreResult : expressionAtomCore nested block input with
  | invariant error => simp [coreResult] at parsed
  | ok coreValue afterCore =>
      simp only [coreResult] at parsed
      have strict := expressionAtomCore_cursor_lt_onSuccess nested block
        nestedMonotone blockCursor coreResult
      cases parsed
      exact strict
  | reject failure failedState =>
      simp only [coreResult] at parsed
      let rewound : State := { failedState with cursor := input.cursor }
      change (if isAtomBoundary rewound then Reply.reject failure rewound
        else recoverAtom (rewound.emit failure.toDiagnostic)) =
          .ok value next at parsed
      split at parsed
      · contradiction
      · simpa [rewound, State.emit] using
          recoverAtom_cursor_lt_onSuccess parsed

/-- Public atom success starts at its caller's current token. -/
theorem expressionAtom_startsAtCurrentTokenOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (blockWindow : Parser.PreservesTokenWindow block) :
    Parser.StartsAtCurrentTokenOnSuccess
      (expressionAtom nested block) (·.span) := by
  intro input value next result
  unfold expressionAtom at result
  cases coreResult : expressionAtomCore nested block input with
  | invariant error => simp [coreResult] at result
  | ok coreValue afterCore =>
      simp only [coreResult] at result
      have starts := expressionAtomCore_startsAtCurrentTokenOnSuccess
        nested block input coreValue afterCore coreResult
      cases result
      exact starts
  | reject failure failedState =>
      simp only [coreResult] at result
      have coreShape := expressionAtomCore_preservesTokenWindow nested block
        nestedWindow blockWindow input
      rw [coreResult] at coreShape
      let rewound : State := { failedState with cursor := input.cursor }
      change (if isAtomBoundary rewound then Reply.reject failure rewound
        else recoverAtom (rewound.emit failure.toDiagnostic)) =
          .ok value next at result
      split at result
      · contradiction
      · rcases (recoverAtom_ok_state_shape result).2 with
          ⟨token, found, starts⟩
        refine ⟨token, ?_, starts⟩
        unfold State.peek? at found ⊢
        simpa [rewound, State.emit, coreShape.1, coreShape.2] using found

/-- An optional bound that finds none stays at its input, before a `:` or a `]`. -/
theorem optionalBound_eq_ok_none {nested : Parser Expr} {input next : State}
    (result : optionalBound nested input = .ok none next) :
    next = input ∧ (isSymbol input .colon || isSymbol input .rightBracket) = true := by
  unfold optionalBound at result
  split at result
  · rename_i ends
    cases result
    exact ⟨rfl, ends⟩
  · cases nestedResult : nested input with
    | invariant error => simp [nestedResult] at result
    | reject failure rejected => simp [nestedResult] at result
    | ok bound afterBound => simp [nestedResult] at result

/-- An optional bound that finds one is its nested expression, where no `:` or
`]` is next. -/
theorem optionalBound_eq_ok_some {nested : Parser Expr} {input next : State} {bound : Expr}
    (result : optionalBound nested input = .ok (some bound) next) :
    (isSymbol input .colon || isSymbol input .rightBracket) = false ∧
      nested input = .ok bound next := by
  unfold optionalBound at result
  split at result
  · cases result
  · rename_i ends
    refine ⟨Bool.eq_false_iff.mpr ends, ?_⟩
    cases nestedResult : nested input with
    | invariant error => simp [nestedResult] at result
    | reject failure rejected => simp [nestedResult] at result
    | ok value afterBound =>
        simp only [nestedResult, Reply.ok.injEq, Option.some.injEq] at result
        rcases result with ⟨rfl, rfl⟩
        rfl

/-- An optional bound's rejection is its nested expression's, where no `:` or
`]` is next. -/
theorem optionalBound_eq_reject {nested : Parser Expr} {input rejected : State}
    {failure : Failure} (result : optionalBound nested input = .reject failure rejected) :
    (isSymbol input .colon || isSymbol input .rightBracket) = false ∧
      nested input = .reject failure rejected := by
  unfold optionalBound at result
  split at result
  · cases result
  · rename_i ends
    refine ⟨Bool.eq_false_iff.mpr ends, ?_⟩
    cases nestedResult : nested input with
    | invariant error => simp [nestedResult] at result
    | ok value afterBound => simp [nestedResult] at result
    | reject actual next =>
        simp only [nestedResult, Reply.reject.injEq] at result
        rcases result with ⟨rfl, rfl⟩
        rfl

/-- Where an optional bound finds none, a `:` or a `]` is next. -/
theorem boundEndsAt_of_isSymbol {input : State}
    (ends : (isSymbol input .colon || isSymbol input .rightBracket) = true) :
    DeclarativeGrammar.BoundEndsAt input.declarativeRemainder := by
  rintro ⟨colonAbsent, closingAbsent⟩
  simp only [Bool.or_eq_true] at ends
  rcases ends with colon | closing
  · rcases symbol_eq_ok_of_isSymbol_eq_true .colon .expression colon with ⟨token, result⟩
    exact colonAbsent ⟨token.span, (symbol_success_exactTokenParses .colon .expression result).1⟩
  · rcases symbol_eq_ok_of_isSymbol_eq_true .rightBracket .expression closing with
      ⟨token, result⟩
    exact closingAbsent
      ⟨token.span, (symbol_success_exactTokenParses .rightBracket .expression result).1⟩

/-- Where an optional bound reads an expression, no `:` or `]` is next. -/
theorem boundAbsent_of_isSymbol {input : State}
    (ends : (isSymbol input .colon || isSymbol input .rightBracket) = false) :
    DeclarativeGrammar.TokenKindAbsentAt input.tokens input.window.endIndex input.cursor
        (.symbol .colon) ∧
      DeclarativeGrammar.TokenKindAbsentAt input.tokens input.window.endIndex input.cursor
        (.symbol .rightBracket) := by
  simp only [Bool.or_eq_false_iff] at ends
  exact ⟨symbolAbsentAt_of_isSymbol_eq_false .colon ends.1,
    symbolAbsentAt_of_isSymbol_eq_false .rightBracket ends.2⟩

theorem optionalBound_preservesTokenWindow (nested : Parser Expr)
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (optionalBound nested) := by
  intro input
  have shape := nestedWindow input
  unfold optionalBound
  split
  · exact ⟨rfl, rfl⟩
  · cases result : nested input with
    | invariant error => trivial
    | reject failure rejected => rw [result] at shape; exact shape
    | ok bound next => rw [result] at shape; exact shape

theorem optionalBound_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedTokens : Parser.PreservesTokensOnSuccess nested) :
    Parser.PreservesTokensOnSuccess (optionalBound nested) := by
  intro input bound next parsed
  cases bound with
  | none =>
      obtain ⟨rfl, -⟩ := optionalBound_eq_ok_none parsed
      rfl
  | some value => exact nestedTokens input value next (optionalBound_eq_ok_some parsed).2

theorem optionalBound_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    Parser.CursorMonotoneOnSuccess (optionalBound nested) := by
  intro input bound next parsed
  cases bound with
  | none =>
      obtain ⟨rfl, -⟩ := optionalBound_eq_ok_none parsed
      exact Nat.le_refl _
  | some value => exact nestedCursor input value next (optionalBound_eq_ok_some parsed).2

/-- An optional bound keeps the provenance of its expression. -/
theorem optionalBound_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid)) :
    (optionalBound nested).ValidFor
      (fun file bound => ∀ value ∈ bound, Expr.ValidFor statementValid file value) := by
  intro input inputValid
  have reply := nestedValid input inputValid
  unfold optionalBound
  split
  · exact ⟨by simp, inputValid, rfl⟩
  · cases result : nested input with
    | invariant error => trivial
    | reject failure rejected => rw [result] at reply; exact reply
    | ok bound next =>
        rw [result] at reply
        exact ⟨by simpa using reply.1, reply.2.1, reply.2.2⟩

/-- Where an optional bound finds none and no `:` follows, a `]` is next. -/
theorem rightBracket_of_bound_end {input : State}
    (ends : (isSymbol input .colon || isSymbol input .rightBracket) = true)
    (notColon : ¬ isSymbol input .colon = true) : isSymbol input .rightBracket = true := by
  simp only [Bool.or_eq_true] at ends
  exact ends.resolve_left notColon

/-- What a `[` holds keeps every ordinary token window. -/
theorem bracketContents_preservesTokenWindow (nested : Parser Expr)
    (nestedWindow : Parser.PreservesTokenWindow nested) (openingSpan : SourceSpan) :
    Parser.PreservesTokenWindow (bracketContents nested openingSpan) := by
  intro input
  have startShape := optionalBound_preservesTokenWindow nested nestedWindow input
  unfold bracketContents
  cases startResult : optionalBound nested input with
  | invariant error => trivial
  | reject failure rejected => rw [startResult] at startShape; exact startShape
  | ok start afterStart =>
      rw [startResult] at startShape
      simp only
      split
      · have colonShape := symbol_preservesTokenWindow .colon .expression afterStart
        cases colonResult : symbol .colon .expression afterStart with
        | invariant error => trivial
        | reject failure rejected =>
            rw [colonResult] at colonShape
            exact colonShape.trans startShape
        | ok colon afterColon =>
            rw [colonResult] at colonShape
            simp only
            have stopShape := optionalBound_preservesTokenWindow nested nestedWindow afterColon
            cases stopResult : optionalBound nested afterColon with
            | invariant error => trivial
            | reject failure rejected =>
                rw [stopResult] at stopShape
                exact (stopShape.trans colonShape).trans startShape
            | ok stop next =>
                rw [stopResult] at stopShape
                exact (stopShape.trans colonShape).trans startShape
      · cases start with
        | some index => exact startShape
        | none => exact startShape

theorem bracketContents_preservesTokensOnSuccess (nested : Parser Expr)
    (nestedTokens : Parser.PreservesTokensOnSuccess nested) (openingSpan : SourceSpan) :
    Parser.PreservesTokensOnSuccess (bracketContents nested openingSpan) := by
  intro input contents next parsed
  have boundTokens := optionalBound_preservesTokensOnSuccess nested nestedTokens
  unfold bracketContents at parsed
  cases startResult : optionalBound nested input with
  | invariant error => simp [startResult] at parsed
  | reject failure rejected => simp [startResult] at parsed
  | ok start afterStart =>
      have startTokens := boundTokens input start afterStart startResult
      simp only [startResult] at parsed
      split at parsed
      · cases colonResult : symbol .colon .expression afterStart with
        | invariant error => simp [colonResult] at parsed
        | reject failure rejected => simp [colonResult] at parsed
        | ok colon afterColon =>
            have colonTokens := symbol_preservesTokensOnSuccess .colon .expression afterStart
              colon afterColon colonResult
            simp only [colonResult] at parsed
            cases stopResult : optionalBound nested afterColon with
            | invariant error => simp [stopResult] at parsed
            | reject failure rejected => simp [stopResult] at parsed
            | ok stop afterStop =>
                simp only [stopResult, Reply.ok.injEq] at parsed
                rcases parsed with ⟨rfl, rfl⟩
                exact ((boundTokens afterColon stop afterStop stopResult).trans
                  colonTokens).trans startTokens
      · cases start with
        | some index =>
            simp only [Reply.ok.injEq] at parsed
            rcases parsed with ⟨rfl, rfl⟩
            exact startTokens
        | none =>
            simp only [Reply.ok.injEq] at parsed
            rcases parsed with ⟨rfl, rfl⟩
            exact startTokens

theorem bracketContents_cursorMonotoneOnSuccess (nested : Parser Expr)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) (openingSpan : SourceSpan) :
    Parser.CursorMonotoneOnSuccess (bracketContents nested openingSpan) := by
  intro input contents next parsed
  have boundCursor := optionalBound_cursorMonotoneOnSuccess nested nestedCursor
  unfold bracketContents at parsed
  cases startResult : optionalBound nested input with
  | invariant error => simp [startResult] at parsed
  | reject failure rejected => simp [startResult] at parsed
  | ok start afterStart =>
      have startCursor := boundCursor input start afterStart startResult
      simp only [startResult] at parsed
      split at parsed
      · cases colonResult : symbol .colon .expression afterStart with
        | invariant error => simp [colonResult] at parsed
        | reject failure rejected => simp [colonResult] at parsed
        | ok colon afterColon =>
            have colonCursor := symbol_cursorMonotoneOnSuccess .colon .expression afterStart
              colon afterColon colonResult
            simp only [colonResult] at parsed
            cases stopResult : optionalBound nested afterColon with
            | invariant error => simp [stopResult] at parsed
            | reject failure rejected => simp [stopResult] at parsed
            | ok stop afterStop =>
                simp only [stopResult, Reply.ok.injEq] at parsed
                rcases parsed with ⟨rfl, rfl⟩
                exact Nat.le_trans startCursor
                  (Nat.le_trans colonCursor (boundCursor afterColon stop afterStop stopResult))
      · cases start with
        | some index =>
            simp only [Reply.ok.injEq] at parsed
            rcases parsed with ⟨rfl, rfl⟩
            exact startCursor
        | none =>
            simp only [Reply.ok.injEq] at parsed
            rcases parsed with ⟨rfl, rfl⟩
            exact startCursor

/-- After a `[` read from a valid state, the brackets from it to the next token
are valid. -/
theorem leftBracket_bracketsValid {input afterOpening : State} {opening : Token}
    (inputValid : input.ValidFor)
    (openingResult : symbol .leftBracket .expression input = .ok opening afterOpening) :
    ∀ token, afterOpening.peek? = some token →
      (SourceSpan.cover opening.span token.span).ValidFor afterOpening.file := by
  intro token found
  obtain ⟨openingFound, afterEq⟩ := symbol_ok_state_shape .leftBracket .expression openingResult
  subst afterEq
  have openingAt := State.getElem?_eq_some_of_peek?_eq_some openingFound
  have tokenAt : input.tokens[input.cursor + 1]? = some token :=
    State.getElem?_eq_some_of_peek?_eq_some found
  have separated := inputValid.token_end_le_token_start_of_getElem?_lt openingAt tokenAt
    (Nat.lt_succ_self _)
  have openingValid := inputValid.token_span_validFor_of_getElem?_eq_some openingAt
  have tokenValid := inputValid.token_span_validFor_of_getElem?_eq_some tokenAt
  exact SourceSpan.cover_validFor openingValid tokenValid
    (Nat.le_trans openingValid.2.1 (Nat.le_trans separated tokenValid.2.1))

/-- What a `[` holds keeps the provenance of its expressions. `a[]`'s error
lies over brackets that open at `openingSpan`, which reach validly to any next
token. -/
theorem bracketContents_validFor (nested : Parser Expr)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (openingSpan : SourceSpan) (input : State) (inputValid : input.ValidFor)
    (bracketsValid : ∀ token, input.peek? = some token →
      (SourceSpan.cover openingSpan token.span).ValidFor input.file) :
    (bracketContents nested openingSpan input).ValidFor input
      (BracketContents.ValidFor statementValid) := by
  have startReply := optionalBound_validFor nested statementValid nestedValid input inputValid
  unfold bracketContents
  cases startResult : optionalBound nested input with
  | invariant error => trivial
  | reject failure rejected => rw [startResult] at startReply; exact startReply
  | ok start afterStart =>
      rw [startResult] at startReply
      simp only
      split
      · have colonReply := symbol_validFor .colon .expression afterStart startReply.2.1
        cases colonResult : symbol .colon .expression afterStart with
        | invariant error => trivial
        | reject failure rejected =>
            rw [colonResult] at colonReply
            exact colonReply.of_file_eq startReply.2.2
        | ok colon afterColon =>
            rw [colonResult] at colonReply
            simp only
            have stopReply := optionalBound_validFor nested statementValid nestedValid
              afterColon colonReply.2.1
            cases stopResult : optionalBound nested afterColon with
            | invariant error => trivial
            | reject failure rejected =>
                rw [stopResult] at stopReply
                exact stopReply.of_file_eq (colonReply.2.2.trans startReply.2.2)
            | ok stop next =>
                rw [stopResult] at stopReply
                have colonValid : colon.span.ValidFor input.file := by
                  simpa only [Located.ValidFor, startReply.2.2] using colonReply.1
                have stopValid : ∀ value ∈ stop,
                    Expr.ValidFor statementValid input.file value := by
                  simpa only [colonReply.2.2, startReply.2.2] using stopReply.1
                exact ⟨⟨startReply.1, colonValid, stopValid⟩, stopReply.2.1,
                  stopReply.2.2.trans (colonReply.2.2.trans startReply.2.2)⟩
      · rename_i notColon
        cases start with
        | some index =>
            exact ⟨show Expr.ValidFor statementValid input.file index by simpa using startReply.1,
              startReply.2.1, startReply.2.2⟩
        | none =>
            obtain ⟨afterEq, ends⟩ := optionalBound_eq_ok_none startResult
            rw [afterEq] at notColon ⊢
            rcases symbol_eq_ok_of_isSymbol_eq_true .rightBracket .expression
                (rightBracket_of_bound_end ends notColon) with ⟨token, closingResult⟩
            have peekEq := (symbol_ok_state_shape .rightBracket .expression closingResult).1
            have spanEq : input.currentSpan = token.span := by
              simp only [State.currentSpan, peekEq]
            refine ⟨trivial, inputValid.emit_validFor _ ?_, rfl⟩
            simpa only [emptyIndexDiagnostic, spanEq] using bracketsValid token peekEq

/-- The postfix loop preserves every ordinary token window. -/
theorem postfixTail_preservesTokenWindow
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    ∀ fuel base,
      Parser.PreservesTokenWindow (postfixTail nested block fuel base) := by
  intro fuel
  induction fuel with
  | zero => intro base input; trivial
  | succ fuel inductionHypothesis =>
      intro base input
      unfold postfixTail
      by_cases indexed : isSymbol input .leftBracket
      · simp only [indexed, ite_true]
        have openingShape :=
          symbol_preservesTokenWindow .leftBracket .expression input
        cases openingResult : symbol .leftBracket .expression input with
        | invariant error => trivial
        | reject failure rejected =>
            rw [openingResult] at openingShape
            exact openingShape
        | ok opening afterOpening =>
            rw [openingResult] at openingShape
            simp only
            have indexShape := bracketContents_preservesTokenWindow nested nestedWindow
              opening.span afterOpening
            cases indexResult : bracketContents nested opening.span afterOpening with
            | invariant error => trivial
            | reject failure rejected =>
                rw [indexResult] at indexShape
                exact indexShape.trans openingShape
            | ok contents next =>
                rw [indexResult] at indexShape
                simp only
                have closingShape :=
                  symbol_preservesTokenWindow .rightBracket .expression next
                cases closingResult : symbol .rightBracket .expression next with
                | invariant error => trivial
                | reject failure rejected =>
                    rw [closingResult] at closingShape
                    exact (closingShape.trans indexShape).trans openingShape
                | ok closing afterClosing =>
                    rw [closingResult] at closingShape
                    exact (((inductionHypothesis
                        (contents.apply base opening.span closing.span)
                        afterClosing).trans closingShape).trans
                        indexShape).trans openingShape
      · simp only [indexed, Bool.false_eq_true, ite_false]
        by_cases called : isSymbol input .leftParen
        · simp only [called, ite_true]
          have argumentsShape :
              ((delimitedNoTrailing .leftParen .rightParen true nested
                .expression .expression) input).PreservesTokenWindow input := by
            simpa only [delimitedNoTrailing] using
              (delimitedWithPolicy_preservesTokenWindow .leftParen .rightParen
                true false nested .expression .expression nestedWindow input)
          cases argumentsResult :
              delimitedNoTrailing .leftParen .rightParen true nested
                .expression .expression input with
          | invariant error => trivial
          | reject failure rejected =>
              rw [argumentsResult] at argumentsShape
              exact argumentsShape
          | ok arguments next =>
              rw [argumentsResult] at argumentsShape
              exact (inductionHypothesis {
                span := SourceSpan.cover base.span arguments.span
                value := .call base arguments
              } next).trans argumentsShape
        · simp only [called, Bool.false_eq_true, ite_false]
          by_cases field : isSymbol input .dot
          · simp only [field, ite_true]
            have dotShape := symbol_preservesTokenWindow .dot .expression input
            cases dotResult : symbol .dot .expression input with
            | invariant error => trivial
            | reject failure rejected =>
                rw [dotResult] at dotShape
                exact dotShape
            | ok dot afterDot =>
                rw [dotResult] at dotShape
                simp only
                have nameShape := identifier_preservesTokenWindow
                  .expression afterDot
                cases nameResult : identifier .expression afterDot with
                | invariant error => trivial
                | reject failure rejected =>
                    rw [nameResult] at nameShape
                    exact nameShape.trans dotShape
                | ok name next =>
                    rw [nameResult] at nameShape
                    exact ((inductionHypothesis {
                      span := SourceSpan.cover base.span name.span
                      value := .field base dot.span name
                    } next).trans nameShape).trans dotShape
          · simp only [field]
            exact ⟨rfl, rfl⟩

theorem postfixTail_preservesTokensOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedWindow : Parser.PreservesTokenWindow nested)
    (fuel : Nat) (base : Expr) :
    Parser.PreservesTokensOnSuccess (postfixTail nested block fuel base) :=
  (postfixTail_preservesTokenWindow nested block nestedWindow fuel
    base).preservesTokensOnSuccess

/-- Successful postfix parsing never rewinds its caller. -/
theorem postfixTail_cursorMonotoneOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    ∀ fuel base,
      Parser.CursorMonotoneOnSuccess (postfixTail nested block fuel base) := by
  intro fuel
  induction fuel with
  | zero =>
      intro base input expression final parsed
      unfold postfixTail at parsed
      contradiction
  | succ fuel inductionHypothesis =>
      intro base input expression final parsed
      unfold postfixTail at parsed
      by_cases indexed : isSymbol input .leftBracket
      · simp only [indexed, ite_true] at parsed
        cases openingResult : symbol .leftBracket .expression input with
        | invariant error => simp [openingResult] at parsed
        | reject failure rejected => simp [openingResult] at parsed
        | ok opening afterOpening =>
            simp only [openingResult] at parsed
            cases indexResult : bracketContents nested opening.span afterOpening with
            | invariant error => simp [indexResult] at parsed
            | reject failure rejected => simp [indexResult] at parsed
            | ok contents next =>
                simp only [indexResult] at parsed
                cases closingResult : symbol .rightBracket .expression next with
                | invariant error => simp [closingResult] at parsed
                | reject failure rejected => simp [closingResult] at parsed
                | ok closing afterClosing =>
                    simp only [closingResult] at parsed
                    exact Nat.le_trans
                      (symbol_cursorMonotoneOnSuccess .leftBracket .expression
                        input opening afterOpening openingResult)
                      (Nat.le_trans
                        (bracketContents_cursorMonotoneOnSuccess nested nestedCursor
                          opening.span afterOpening contents next indexResult)
                        (Nat.le_trans
                          (symbol_cursorMonotoneOnSuccess .rightBracket
                            .expression next closing afterClosing closingResult)
                          (inductionHypothesis _ afterClosing expression final
                            parsed)))
      · simp only [indexed, Bool.false_eq_true, ite_false] at parsed
        by_cases called : isSymbol input .leftParen
        · simp only [called, ite_true] at parsed
          cases argumentsResult :
              delimitedNoTrailing .leftParen .rightParen true nested
                .expression .expression input with
          | invariant error => simp [argumentsResult] at parsed
          | reject failure rejected => simp [argumentsResult] at parsed
          | ok arguments next =>
              simp only [argumentsResult] at parsed
              exact Nat.le_trans
                (delimitedNoTrailing_cursorMonotoneOnSuccess .leftParen
                  .rightParen true nested .expression .expression input
                    arguments next argumentsResult)
                (inductionHypothesis _ next expression final parsed)
        · simp only [called, Bool.false_eq_true, ite_false] at parsed
          by_cases field : isSymbol input .dot
          · simp only [field, ite_true] at parsed
            cases dotResult : symbol .dot .expression input with
            | invariant error => simp [dotResult] at parsed
            | reject failure rejected => simp [dotResult] at parsed
            | ok dot afterDot =>
                simp only [dotResult] at parsed
                cases nameResult : identifier .expression afterDot with
                | invariant error => simp [nameResult] at parsed
                | reject failure rejected => simp [nameResult] at parsed
                | ok name next =>
                    simp only [nameResult] at parsed
                    exact Nat.le_trans
                      (symbol_cursorMonotoneOnSuccess .dot .expression input dot
                        afterDot dotResult)
                      (Nat.le_trans
                        (identifier_cursorMonotoneOnSuccess .expression afterDot
                          name next nameResult)
                        (inductionHypothesis _ next expression final parsed))
          · simp only [field] at parsed
            cases parsed
            exact Nat.le_refl _

/-- Every successful postfix tail retains its original base's left edge. -/
theorem postfixTail_preservesBaseStartOnSuccess
    (nested : Parser Expr) (block : Parser Block) :
    ∀ fuel base input expression final,
      postfixTail nested block fuel base input = .ok expression final →
      expression.span.startByte = base.span.startByte := by
  intro fuel
  induction fuel with
  | zero => intros; contradiction
  | succ fuel inductionHypothesis =>
      intro base input expression final parsed
      unfold postfixTail at parsed
      by_cases indexed : isSymbol input .leftBracket
      · simp only [indexed, ite_true] at parsed
        cases openingResult : symbol .leftBracket .expression input with
        | invariant error => simp [openingResult] at parsed
        | reject failure rejected => simp [openingResult] at parsed
        | ok opening afterOpening =>
            simp only [openingResult] at parsed
            cases indexResult : bracketContents nested opening.span afterOpening with
            | invariant error => simp [indexResult] at parsed
            | reject failure rejected => simp [indexResult] at parsed
            | ok contents next =>
                simp only [indexResult] at parsed
                cases closingResult : symbol .rightBracket .expression next with
                | invariant error => simp [closingResult] at parsed
                | reject failure rejected => simp [closingResult] at parsed
                | ok closing afterClosing =>
                    simp only [closingResult] at parsed
                    calc
                      expression.span.startByte =
                          (contents.apply base opening.span closing.span).span.startByte :=
                        inductionHypothesis (contents.apply base opening.span closing.span)
                          afterClosing expression final parsed
                      _ = base.span.startByte := by rw [BracketContents.apply_span]; rfl
      · simp only [indexed, Bool.false_eq_true, ite_false] at parsed
        by_cases called : isSymbol input .leftParen
        · simp only [called, ite_true] at parsed
          cases argumentsResult :
              delimitedNoTrailing .leftParen .rightParen true nested
                .expression .expression input with
          | invariant error => simp [argumentsResult] at parsed
          | reject failure rejected => simp [argumentsResult] at parsed
          | ok arguments next =>
              simp only [argumentsResult] at parsed
              calc
                expression.span.startByte =
                    (SourceSpan.cover base.span arguments.span).startByte :=
                  inductionHypothesis {
                    span := SourceSpan.cover base.span arguments.span
                    value := .call base arguments
                  } next expression final parsed
                _ = base.span.startByte := rfl
        · simp only [called, Bool.false_eq_true, ite_false] at parsed
          by_cases field : isSymbol input .dot
          · simp only [field, ite_true] at parsed
            cases dotResult : symbol .dot .expression input with
            | invariant error => simp [dotResult] at parsed
            | reject failure rejected => simp [dotResult] at parsed
            | ok dot afterDot =>
                simp only [dotResult] at parsed
                cases nameResult : identifier .expression afterDot with
                | invariant error => simp [nameResult] at parsed
                | reject failure rejected => simp [nameResult] at parsed
                | ok name next =>
                    simp only [nameResult] at parsed
                    calc
                      expression.span.startByte =
                          (SourceSpan.cover base.span name.span).startByte :=
                        inductionHypothesis {
                          span := SourceSpan.cover base.span name.span
                          value := .field base dot.span name
                        } next expression final parsed
                      _ = base.span.startByte := rfl
          · simp only [field] at parsed
            cases parsed
            rfl

/-- Postfix parsing preserves token windows when its atom and leaves do. -/
theorem expressionPostfix_preservesTokenWindow
    (nested : Parser Expr) (block : Parser Block)
    (atomWindow : Parser.PreservesTokenWindow (expressionAtom nested block))
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokenWindow (expressionPostfix nested block) := by
  intro input
  unfold expressionPostfix
  have atomShape := atomWindow input
  cases atomResult : expressionAtom nested block input with
  | invariant error => trivial
  | reject failure rejected => rw [atomResult] at atomShape; exact atomShape
  | ok base next =>
      rw [atomResult] at atomShape
      exact (postfixTail_preservesTokenWindow nested block nestedWindow
        (next.remainingCount + 1) base next).trans atomShape

theorem expressionPostfix_preservesTokensOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (atomWindow : Parser.PreservesTokenWindow (expressionAtom nested block))
    (nestedWindow : Parser.PreservesTokenWindow nested) :
    Parser.PreservesTokensOnSuccess (expressionPostfix nested block) :=
  (expressionPostfix_preservesTokenWindow nested block atomWindow
    nestedWindow).preservesTokensOnSuccess

/-- Postfix parsing never rewinds when its atom and recursive leaves do not. -/
theorem expressionPostfix_cursorMonotoneOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (atomCursor : Parser.CursorMonotoneOnSuccess (expressionAtom nested block))
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    Parser.CursorMonotoneOnSuccess (expressionPostfix nested block) := by
  intro input expression final parsed
  unfold expressionPostfix at parsed
  cases atomResult : expressionAtom nested block input with
  | invariant error => simp [atomResult] at parsed
  | reject failure rejected => simp [atomResult] at parsed
  | ok base next =>
      simp only [atomResult] at parsed
      exact Nat.le_trans (atomCursor input base next atomResult)
        (postfixTail_cursorMonotoneOnSuccess nested block nestedCursor
          (next.remainingCount + 1) base next expression final parsed)

/-- Concrete postfix success is strict because its atom is strict. -/
theorem expressionPostfix_cursor_lt_onSuccess
    (nested : Parser Expr) (block : Parser Block)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested)
    (blockCursor : Parser.CursorMonotoneOnSuccess block)
    {input final : State} {expression : Expr}
    (parsed : expressionPostfix nested block input = .ok expression final) :
    input.cursor < final.cursor := by
  unfold expressionPostfix at parsed
  cases atomResult : expressionAtom nested block input with
  | invariant error => simp [atomResult] at parsed
  | reject failure rejected => simp [atomResult] at parsed
  | ok base next =>
      simp only [atomResult] at parsed
      exact Nat.lt_of_lt_of_le
        (expressionAtom_cursor_lt_onSuccess nested block nestedCursor
          blockCursor atomResult)
        (postfixTail_cursorMonotoneOnSuccess nested block nestedCursor
          (next.remainingCount + 1) base next expression final parsed)

/-- A postfix expression starts at the same token as its atom. -/
theorem expressionPostfix_startsAtCurrentTokenOnSuccess
    (nested : Parser Expr) (block : Parser Block)
    (atomStarts : Parser.StartsAtCurrentTokenOnSuccess
      (expressionAtom nested block) (·.span)) :
    Parser.StartsAtCurrentTokenOnSuccess
      (expressionPostfix nested block) (·.span) := by
  intro input expression final parsed
  unfold expressionPostfix at parsed
  cases atomResult : expressionAtom nested block input with
  | invariant error => simp [atomResult] at parsed
  | reject failure rejected => simp [atomResult] at parsed
  | ok base next =>
      simp only [atomResult] at parsed
      rcases atomStarts input base next atomResult with
        ⟨token, found, starts⟩
      have retained := postfixTail_preservesBaseStartOnSuccess nested block
        (next.remainingCount + 1) base next expression final parsed
      exact ⟨token, found, starts.trans retained.symm⟩

/-- The postfix loop retains its base and every suffix source range. -/
theorem postfixTail_validFor
    (nested : Parser Expr) (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedTokens : Parser.PreservesTokensOnSuccess nested)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    ∀ fuel base input,
      input.ValidFor →
      Expr.ValidFor statementValid input.file base →
      (∀ token, input.peek? = some token →
        base.span.startByte ≤ token.span.startByte) →
      (postfixTail nested block fuel base input).ValidFor input
        (Expr.ValidFor statementValid) := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel inductionHypothesis =>
      intro base input inputValid baseValid baseBefore
      unfold postfixTail
      by_cases indexed : isSymbol input .leftBracket
      · simp only [indexed, ite_true]
        cases openingResult : symbol .leftBracket .expression input with
        | invariant error => trivial
        | reject failure rejected =>
            have reply := symbol_validFor .leftBracket .expression input inputValid
            rw [openingResult] at reply
            exact reply
        | ok opening afterOpening =>
            have openingReply := symbol_validFor .leftBracket .expression input
              inputValid
            rw [openingResult] at openingReply
            simp only
            cases indexResult : bracketContents nested opening.span afterOpening with
            | invariant error => trivial
            | reject failure rejected =>
                have reply := bracketContents_validFor nested statementValid nestedValid
                  opening.span afterOpening openingReply.2.1
                  (leftBracket_bracketsValid inputValid openingResult)
                rw [indexResult] at reply
                exact reply.of_file_eq openingReply.2.2
            | ok contents next =>
                have indexReply := bracketContents_validFor nested statementValid nestedValid
                  opening.span afterOpening openingReply.2.1
                  (leftBracket_bracketsValid inputValid openingResult)
                rw [indexResult] at indexReply
                simp only
                cases closingResult : symbol .rightBracket .expression next with
                | invariant error => trivial
                | reject failure rejected =>
                    have reply := symbol_validFor .rightBracket .expression next
                      indexReply.2.1
                    rw [closingResult] at reply
                    exact reply.of_file_eq
                      (indexReply.2.2.trans openingReply.2.2)
                | ok closing afterClosing =>
                    have closingReply := symbol_validFor .rightBracket
                      .expression next indexReply.2.1
                    rw [closingResult] at closingReply
                    have openingShape := symbol_ok_state_shape .leftBracket
                      .expression openingResult
                    have closingShape := symbol_ok_state_shape .rightBracket
                      .expression closingResult
                    have openingAt :=
                      State.getElem?_eq_some_of_peek?_eq_some openingShape.1
                    have closingAtNext :=
                      State.getElem?_eq_some_of_peek?_eq_some closingShape.1
                    have openingTokens := symbol_preservesTokensOnSuccess
                      .leftBracket .expression input opening afterOpening
                        openingResult
                    have indexTokens := bracketContents_preservesTokensOnSuccess nested
                      nestedTokens opening.span afterOpening contents next indexResult
                    have closingAt : input.tokens[next.cursor]? = some closing := by
                      simpa [indexTokens, openingTokens] using closingAtNext
                    have separated :=
                      inputValid.token_end_le_token_start_of_getElem?_lt
                        openingAt closingAt
                        (Nat.lt_of_lt_of_le
                          (acceptToken_cursor_lt_onSuccess
                            (.symbol .leftBracket) .expression
                            (· == .symbol .leftBracket) openingResult)
                          (bracketContents_cursorMonotoneOnSuccess nested nestedCursor
                            opening.span afterOpening contents next indexResult))
                    have openingSpan : opening.span.ValidFor input.file := by
                      simpa only [Located.ValidFor] using openingReply.1
                    have closingSpan : closing.span.ValidFor input.file := by
                      simpa only [Located.ValidFor, indexReply.2.2,
                        openingReply.2.2] using closingReply.1
                    have indexValid : contents.ValidFor statementValid input.file := by
                      simpa [openingReply.2.2] using indexReply.1
                    have bracketsValid := SourceSpan.cover_validFor openingSpan
                      closingSpan (Nat.le_trans openingSpan.2.1
                        (Nat.le_trans separated closingSpan.2.1))
                    have baseToClosing : base.span.startByte ≤
                        closing.span.endByte := Nat.le_trans
                      (baseBefore opening openingShape.1)
                      (Nat.le_trans openingSpan.2.1
                        (Nat.le_trans separated closingSpan.2.1))
                    let combined : Expr := contents.apply base opening.span closing.span
                    have combinedValid : Expr.ValidFor statementValid input.file
                        combined := BracketContents.apply_validFor indexValid baseValid
                      bracketsValid (SourceSpan.cover_validFor baseValid.span_valid
                        closingSpan baseToClosing)
                    have resultFileEq : afterClosing.file = input.file :=
                      closingReply.2.2.trans
                        (indexReply.2.2.trans openingReply.2.2)
                    have closingTokens := symbol_preservesTokensOnSuccess
                      .rightBracket .expression next closing afterClosing
                        closingResult
                    have combinedBefore : ∀ future,
                        afterClosing.peek? = some future →
                        combined.span.startByte ≤ future.span.startByte := by
                      intro future futureFound
                      show (contents.apply base opening.span closing.span).span.startByte ≤ _
                      rw [BracketContents.apply_span]
                      have futureAtAfter :=
                        State.getElem?_eq_some_of_peek?_eq_some futureFound
                      have futureAt : input.tokens[afterClosing.cursor]? =
                          some future := by
                        simpa [closingTokens, indexTokens, openingTokens] using
                          futureAtAfter
                      have beforeFuture :=
                        inputValid.token_end_le_token_start_of_getElem?_lt
                          openingAt futureAt (Nat.lt_of_lt_of_le
                            (acceptToken_cursor_lt_onSuccess
                              (.symbol .leftBracket) .expression
                              (· == .symbol .leftBracket) openingResult)
                            (Nat.le_trans
                              (bracketContents_cursorMonotoneOnSuccess nested nestedCursor
                                opening.span afterOpening contents next indexResult)
                              (symbol_cursorMonotoneOnSuccess .rightBracket
                                .expression next closing afterClosing
                                  closingResult)))
                      exact Nat.le_trans (baseBefore opening openingShape.1)
                        (Nat.le_trans openingSpan.2.1 beforeFuture)
                    exact (inductionHypothesis combined afterClosing
                      closingReply.2.1 (by simpa [resultFileEq] using
                        combinedValid) combinedBefore).of_file_eq resultFileEq
      · simp only [indexed, Bool.false_eq_true, ite_false]
        by_cases called : isSymbol input .leftParen
        · simp only [called, ite_true]
          cases argumentsResult :
              delimitedNoTrailing .leftParen .rightParen true nested
                .expression .expression input with
          | invariant error => trivial
          | reject failure rejected =>
              have reply := delimitedNoTrailing_validFor
                (Expr.ValidFor statementValid) .leftParen .rightParen true
                  nested .expression .expression nestedValid nestedTokens input
                    inputValid
              rw [argumentsResult] at reply
              exact reply
          | ok arguments next =>
              have argumentsReply := delimitedNoTrailing_validFor
                (Expr.ValidFor statementValid) .leftParen .rightParen true
                  nested .expression .expression nestedValid nestedTokens input
                    inputValid
              rw [argumentsResult] at argumentsReply
              rcases delimitedNoTrailing_startsAtCurrentTokenOnSuccess
                  .leftParen .rightParen true nested .expression .expression
                    input arguments next argumentsResult with
                ⟨opening, openingFound, argumentsStart⟩
              have argumentsValid := argumentsReply.1
              have ordered : base.span.startByte ≤ arguments.span.endByte :=
                Nat.le_trans (baseBefore opening openingFound)
                  (by rw [argumentsStart]; exact argumentsValid.1.2.1)
              let combined : Expr := {
                span := SourceSpan.cover base.span arguments.span
                value := .call base arguments
              }
              have combinedValid : Expr.ValidFor statementValid input.file
                  combined := Expr.ValidFor.call
                (SourceSpan.cover_validFor baseValid.span_valid argumentsValid.1
                  ordered) baseValid argumentsValid.1 argumentsValid.2
              have argumentsTokens :=
                delimitedNoTrailing_preservesTokensOnSuccess .leftParen
                  .rightParen true nested .expression .expression nestedTokens
                    input arguments next argumentsResult
              have combinedBefore : ∀ future, next.peek? = some future →
                  combined.span.startByte ≤ future.span.startByte := by
                intro future futureFound
                have openingAt :=
                  State.getElem?_eq_some_of_peek?_eq_some openingFound
                have futureAtNext :=
                  State.getElem?_eq_some_of_peek?_eq_some futureFound
                have futureAt : input.tokens[next.cursor]? = some future := by
                  simpa [argumentsTokens] using futureAtNext
                have beforeFuture :=
                  inputValid.token_end_le_token_start_of_getElem?_lt openingAt
                    futureAt (by
                      apply delimitedWithPolicy_cursor_lt_onSuccess .leftParen
                        .rightParen true false nested .expression .expression
                      simpa only [delimitedNoTrailing] using argumentsResult)
                exact Nat.le_trans (baseBefore opening openingFound)
                  (Nat.le_trans (inputValid.peek?_span_validFor openingFound).2.1
                    beforeFuture)
              exact (inductionHypothesis combined next argumentsReply.2.1
                (by simpa [argumentsReply.2.2] using combinedValid)
                  combinedBefore).of_file_eq argumentsReply.2.2
        · simp only [called, Bool.false_eq_true, ite_false]
          by_cases field : isSymbol input .dot
          · simp only [field, ite_true]
            cases dotResult : symbol .dot .expression input with
            | invariant error => trivial
            | reject failure rejected =>
                have reply := symbol_validFor .dot .expression input inputValid
                rw [dotResult] at reply
                exact reply
            | ok dot afterDot =>
                have dotReply := symbol_validFor .dot .expression input inputValid
                rw [dotResult] at dotReply
                simp only
                cases nameResult : identifier .expression afterDot with
                | invariant error => trivial
                | reject failure rejected =>
                    have reply := identifier_validFor .expression afterDot
                      dotReply.2.1
                    rw [nameResult] at reply
                    exact reply.of_file_eq dotReply.2.2
                | ok name next =>
                    have nameReply := identifier_validFor .expression afterDot
                      dotReply.2.1
                    rw [nameResult] at nameReply
                    rcases identifier_ok_state_shape .expression nameResult with
                      ⟨nameToken, nameFound, nameSpan, nameTokens, nameCursor⟩
                    have dotShape := symbol_ok_state_shape .dot .expression
                      dotResult
                    have dotAt := State.getElem?_eq_some_of_peek?_eq_some
                      dotShape.1
                    have nameAtAfter :=
                      State.getElem?_eq_some_of_peek?_eq_some nameFound
                    have nameAt : input.tokens[afterDot.cursor]? =
                        some nameToken := by
                      simpa [dotShape.2] using nameAtAfter
                    have separated :=
                      inputValid.token_end_le_token_start_of_getElem?_lt dotAt
                        nameAt (by simp [dotShape.2])
                    have dotSpan : dot.span.ValidFor input.file := by
                      simpa only [Located.ValidFor] using dotReply.1
                    have nameValid : name.span.ValidFor input.file := by
                      simpa only [Located.ValidFor, dotReply.2.2] using
                        nameReply.1
                    have ordered : base.span.startByte ≤ name.span.endByte :=
                      Nat.le_trans (baseBefore dot dotShape.1)
                        (Nat.le_trans dotSpan.2.1 (Nat.le_trans separated
                          (by simpa [nameSpan] using nameValid.2.1)))
                    let combined : Expr := {
                      span := SourceSpan.cover base.span name.span
                      value := .field base dot.span name
                    }
                    have combinedValid : Expr.ValidFor statementValid input.file
                        combined := Expr.ValidFor.field
                      (SourceSpan.cover_validFor baseValid.span_valid nameValid
                        ordered) baseValid dotSpan nameValid
                    have resultFileEq := nameReply.2.2.trans dotReply.2.2
                    have combinedBefore : ∀ future, next.peek? = some future →
                        combined.span.startByte ≤ future.span.startByte := by
                      intro future futureFound
                      have futureAtNext :=
                        State.getElem?_eq_some_of_peek?_eq_some futureFound
                      have futureAt : input.tokens[next.cursor]? = some future := by
                        simpa [nameTokens, dotShape.2] using futureAtNext
                      have dotProgress : input.cursor < afterDot.cursor := by
                        rw [dotShape.2]
                        simp
                      have nameProgress : afterDot.cursor < next.cursor := by
                        rw [nameCursor]
                        simp
                      have beforeFuture :=
                        inputValid.token_end_le_token_start_of_getElem?_lt dotAt
                          futureAt (Nat.lt_trans dotProgress nameProgress)
                      exact Nat.le_trans (baseBefore dot dotShape.1)
                        (Nat.le_trans dotSpan.2.1 beforeFuture)
                    exact (inductionHypothesis combined next nameReply.2.1
                      (by simpa [resultFileEq] using combinedValid)
                        combinedBefore).of_file_eq resultFileEq
          · simp only [field]
            exact ⟨baseValid, inputValid, rfl⟩

/-- A complete postfix parser retains its atom and every suffix source range. -/
theorem expressionPostfix_validFor
    (nested : Parser Expr) (block : Parser Block)
    (statementValid : SourceFile → Statement → Prop)
    (atomValid : (expressionAtom nested block).ValidFor
      (Expr.ValidFor statementValid))
    (atomTokens : Parser.PreservesTokensOnSuccess
      (expressionAtom nested block))
    (atomCursorLt : ∀ {input next : State} {value : Expr},
      expressionAtom nested block input = .ok value next →
        input.cursor < next.cursor)
    (atomStarts : Parser.StartsAtCurrentTokenOnSuccess
      (expressionAtom nested block) (·.span))
    (nestedValid : nested.ValidFor (Expr.ValidFor statementValid))
    (nestedTokens : Parser.PreservesTokensOnSuccess nested)
    (nestedCursor : Parser.CursorMonotoneOnSuccess nested) :
    (expressionPostfix nested block).ValidFor
      (Expr.ValidFor statementValid) := by
  intro input inputValid
  unfold expressionPostfix
  cases atomResult : expressionAtom nested block input with
  | invariant error => trivial
  | reject failure rejected =>
      have reply := atomValid input inputValid
      rw [atomResult] at reply
      exact reply
  | ok base next =>
      have atomReply := atomValid input inputValid
      rw [atomResult] at atomReply
      rcases atomStarts input base next atomResult with
        ⟨first, firstFound, baseStart⟩
      have firstAt := State.getElem?_eq_some_of_peek?_eq_some firstFound
      have carrier := atomTokens input base next atomResult
      have baseBefore : ∀ future, next.peek? = some future →
          base.span.startByte ≤ future.span.startByte := by
        intro future futureFound
        have futureAtNext :=
          State.getElem?_eq_some_of_peek?_eq_some futureFound
        have futureAt : input.tokens[next.cursor]? = some future := by
          simpa [carrier] using futureAtNext
        have separated := inputValid.token_end_le_token_start_of_getElem?_lt
          firstAt futureAt (atomCursorLt atomResult)
        calc
          base.span.startByte = first.span.startByte := baseStart.symm
          _ ≤ first.span.endByte :=
            (inputValid.peek?_span_validFor firstFound).2.1
          _ ≤ future.span.startByte := separated
      have recursive := postfixTail_validFor nested block statementValid
        nestedValid nestedTokens nestedCursor (next.remainingCount + 1) base
          next atomReply.2.1
            (by simpa [atomReply.2.2] using atomReply.1) baseBefore
      exact recursive.of_file_eq atomReply.2.2

end ExpressionAtomInternals

end Solcore.Syntax.Parser

/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomLeafTotalityProperties`
-/

/-! Totality for the non-recursive expression-atom leaves. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

theorem expressionName_ordinary : Parser.Ordinary expressionName := by
  intro input
  unfold expressionName
  split
  · exact booleanIdentifier_ordinary input
  · exact (identifier_ordinary .expression) input

theorem expressionName_invariantFreeOnValid :
    Parser.InvariantFreeOnValid expressionName :=
  expressionName_ordinary.invariantFreeOnValid

theorem expressionName_ne_invariant (input : State)
    (error : ParserInvariantError) :
    expressionName input ≠ .invariant error :=
  expressionName_ordinary.ne_invariant input error

theorem expressionName_elementTotalityContract :
    ElementTotalityContract expressionName := {
  validFor := expressionName_validFor.mono (fun _ _ _ => trivial)
  preservesTokenWindow := expressionName_preservesTokenWindow
  cursorLtOnSuccess := expressionName_cursor_lt_onSuccess
  invariantFree := fun input _ error =>
    expressionName_ne_invariant input error
}

theorem literalExpression_invariantFreeOnValid :
    Parser.InvariantFreeOnValid literalExpression := by
  unfold literalExpression
  apply Parser.bind_invariantFreeOnValid coreLiteral_validFor
    coreLiteral_ordinary.invariantFreeOnValid
  intro literal
  exact Parser.pure_invariantFreeOnValid ({
    span := literal.span
    value := .literal literal
  } : Expr)

theorem literalExpression_ne_invariant (input : State)
    (inputValid : input.ValidFor) (error : ParserInvariantError) :
    literalExpression input ≠ .invariant error :=
  literalExpression_invariantFreeOnValid.ne_invariant
    input inputValid error

theorem identifierExpression_invariantFreeOnValid :
    Parser.InvariantFreeOnValid identifierExpression := by
  unfold identifierExpression
  apply Parser.bind_invariantFreeOnValid expressionName_validFor
    expressionName_invariantFreeOnValid
  intro name
  exact Parser.pure_invariantFreeOnValid ({
    span := name.span
    value := .identifier name
  } : Expr)

theorem identifierExpression_ne_invariant (input : State)
    (inputValid : input.ValidFor) (error : ParserInvariantError) :
    identifierExpression input ≠ .invariant error :=
  identifierExpression_invariantFreeOnValid.ne_invariant
    input inputValid error

theorem proxyExpression_invariantFreeOnValid :
    Parser.InvariantFreeOnValid proxyExpression := by
  unfold proxyExpression
  apply Parser.bind_invariantFreeOnValid
    (symbol_validFor .at .expression)
    (symbol_ordinary .at .expression).invariantFreeOnValid
  intro marker
  apply Parser.bind_invariantFreeOnValid typeExpr_validFor
    typeExpr_invariantFreeOnValid
  intro type
  exact Parser.pure_invariantFreeOnValid ({
    span := SourceSpan.cover marker.span type.span
    value := .proxy marker.span type
  } : Expr)

theorem proxyExpression_ne_invariant (input : State)
    (inputValid : input.ValidFor) (error : ParserInvariantError) :
    proxyExpression input ≠ .invariant error :=
  proxyExpression_invariantFreeOnValid.ne_invariant
    input inputValid error

theorem arrayTypeGuard_invariantFreeOnValid (type : TypeExpr) :
    Parser.InvariantFreeOnValid (arrayTypeGuard type) := by
  intro input _
  unfold arrayTypeGuard
  split
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem newArrayHead_invariantFreeOnValid :
    Parser.InvariantFreeOnValid newArrayHead := by
  unfold newArrayHead
  apply Parser.bind_invariantFreeOnValid (contextual_validFor .new .expression)
    (contextual_ordinary .new .expression).invariantFreeOnValid
  intro keyword
  apply Parser.bind_invariantFreeOnValid typeExpr_validFor typeExpr_invariantFreeOnValid
  intro type
  apply Parser.bind_invariantFreeOnValid (arrayTypeGuard_validFor type)
    (arrayTypeGuard_invariantFreeOnValid type)
  intro _
  apply Parser.bind_invariantFreeOnValid (symbol_validFor .leftParen .expression)
    (symbol_ordinary .leftParen .expression).invariantFreeOnValid
  intro _
  exact Parser.pure_invariantFreeOnValid ((keyword, type) : Token × TypeExpr)

theorem newArrayHead_ne_invariant (input : State)
    (inputValid : input.ValidFor) (error : ParserInvariantError) :
    newArrayHead input ≠ .invariant error :=
  newArrayHead_invariantFreeOnValid.ne_invariant input inputValid error

theorem optionalLambdaReturnType_invariantFreeOnValid :
    Parser.InvariantFreeOnValid optionalLambdaReturnType := by
  unfold optionalLambdaReturnType
  apply Parser.bind_invariantFreeOnValid getState_validFor
    Parser.getState_invariantFreeOnValid
  intro state
  split
  · apply Parser.bind_invariantFreeOnValid
      (symbol_validFor .arrow .typeExpr)
      (symbol_ordinary .arrow .typeExpr).invariantFreeOnValid
    intro marker
    apply Parser.bind_invariantFreeOnValid typeExpr_validFor
      typeExpr_invariantFreeOnValid
    intro type
    exact Parser.pure_invariantFreeOnValid (some type)
  · exact Parser.pure_invariantFreeOnValid none

theorem optionalLambdaReturnType_ne_invariant (input : State)
    (inputValid : input.ValidFor) (error : ParserInvariantError) :
    optionalLambdaReturnType input ≠ .invariant error :=
  optionalLambdaReturnType_invariantFreeOnValid.ne_invariant
    input inputValid error

end Solcore.Syntax.Parser.ExpressionAtomInternals

/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomDelimitedFuelTotalityProperties`
-/

/-! Fuel-aware totality for recursive delimited expression atoms. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

/-- Optional leading-dot arguments inherit bounded delimited totality. -/
theorem optionalDotConstructorArguments_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ arguments next,
      optionalDotConstructorArguments nested input = .ok arguments next) ∨
    (∃ failure next,
      optionalDotConstructorArguments nested input = .reject failure next) := by
  by_cases present : isSymbol input .leftParen
  · rcases delimitedWithPolicy_ordinary_of_elementFuel .leftParen .rightParen
        true false nested .expression .expression nestedFuel contract input
        inputValid adequate with
      ⟨values, next, valuesResult⟩ | ⟨failure, rejected, valuesResult⟩
    · exact Or.inl ⟨some values, next, by
        simp only [optionalDotConstructorArguments, getState, bind, present,
          ↓reduceIte, delimitedNoTrailing, valuesResult, pure]⟩
    · exact Or.inr ⟨failure, rejected, by
        simp only [optionalDotConstructorArguments, getState, bind, present,
          ↓reduceIte, delimitedNoTrailing, valuesResult]⟩
  · have absent : isSymbol input .leftParen = false := by
      cases found : isSymbol input .leftParen with
      | false => rfl
      | true => exact False.elim (present found)
    exact Or.inl ⟨none, input, by
      simp only [optionalDotConstructorArguments, getState, bind, absent,
        Bool.false_eq_true, ↓reduceIte, pure]⟩

theorem optionalDotConstructorArguments_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    optionalDotConstructorArguments nested input ≠ .invariant error := by
  intro failed
  rcases optionalDotConstructorArguments_ordinary_of_elementFuel nested
      nestedFuel contract input inputValid adequate with
    ⟨arguments, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

/-- A leading-dot constructor spends its outer fuel before recursive arguments. -/
theorem dotConstructor_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ expression next, dotConstructor nested input = .ok expression next) ∨
    (∃ failure next, dotConstructor nested input = .reject failure next) := by
  rcases (symbol_ordinary .dot .expression) input with
    ⟨dot, afterDot, dotResult⟩ | ⟨failure, rejected, dotResult⟩
  · have dotValid := symbol_validFor .dot .expression input inputValid
    rw [dotResult] at dotValid
    have dotWindow := symbol_preservesTokenWindow .dot .expression input
    rw [dotResult] at dotWindow
    have afterDotAdequate : afterDot.remainingCount < nestedFuel :=
      remainingCount_lt_after_strict_progress dotValid.2.1 dotWindow.2
        (acceptToken_cursor_lt_onSuccess (.symbol .dot) .expression
          (· == .symbol .dot) dotResult) adequate
    rcases expressionName_ordinary afterDot with
      ⟨name, afterName, nameResult⟩ | ⟨failure, rejected, nameResult⟩
    · have nameValid := expressionName_validFor afterDot dotValid.2.1
      rw [nameResult] at nameValid
      have nameWindow := expressionName_preservesTokenWindow afterDot
      rw [nameResult] at nameWindow
      have afterNameAdequate : afterName.remainingCount < nestedFuel :=
        remainingCount_lt_of_cursor_le nameWindow.2
          (Nat.le_of_lt (expressionName_cursor_lt_onSuccess nameResult))
          afterDotAdequate
      rcases optionalDotConstructorArguments_ordinary_of_elementFuel nested
          nestedFuel contract afterName nameValid.2.1 (by omega) with
        ⟨arguments, final, argumentsResult⟩ |
        ⟨failure, rejected, argumentsResult⟩
      · let endSpan := arguments.map (fun values => values.span) |>.getD name.span
        exact Or.inl ⟨{
            span := SourceSpan.cover dot.span endSpan
            value := .dotConstructor dot.span name arguments
          }, final, by
            simp only [dotConstructor, bind, dotResult, nameResult,
              argumentsResult, pure]
            rfl⟩
      · exact Or.inr ⟨failure, rejected, by
          simp only [dotConstructor, bind, dotResult, nameResult,
            argumentsResult]⟩
    · exact Or.inr ⟨failure, rejected, by
        simp only [dotConstructor, bind, dotResult, nameResult]⟩
  · exact Or.inr ⟨failure, rejected, by
      simp only [dotConstructor, bind, dotResult]⟩

theorem dotConstructor_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    dotConstructor nested input ≠ .invariant error := by
  intro failed
  rcases dotConstructor_ordinary_of_elementFuel nested nestedFuel contract
      input inputValid adequate with
    ⟨expression, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

/-- Array literals inherit bounded no-trailing delimited totality. -/
theorem arrayLiteral_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ expression next, arrayLiteral nested input = .ok expression next) ∨
    (∃ failure next, arrayLiteral nested input = .reject failure next) := by
  rcases delimitedWithPolicy_ordinary_of_elementFuel .leftBracket .rightBracket
      true false nested .expression .expression nestedFuel contract input
      inputValid adequate with
    ⟨values, next, valuesResult⟩ | ⟨failure, rejected, valuesResult⟩
  · exact Or.inl ⟨{
        span := values.span
        value := .array values
      }, next, by
        unfold arrayLiteral
        simp only [delimitedNoTrailing, valuesResult, bind, pure]⟩
  · exact Or.inr ⟨failure, rejected, by
      unfold arrayLiteral
      simp only [delimitedNoTrailing, valuesResult, bind]⟩

/-- A name atom inherits the bounded totality of its length. -/
theorem nameAtom_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ expression next, nameAtom nested input = .ok expression next) ∨
    (∃ failure next, nameAtom nested input = .reject failure next) := by
  unfold nameAtom
  rcases newArrayHead_invariantFreeOnValid input inputValid with
    ⟨head, afterOpening, headResult⟩ | ⟨failure, rejected, headResult⟩
  · rcases head with ⟨keyword, type⟩
    simp only [headResult]
    have headValid := newArrayHead_validFor input inputValid
    rw [headResult] at headValid
    have headWindow := newArrayHead_preservesTokenWindow input
    rw [headResult] at headWindow
    have openingAdequate : afterOpening.remainingCount < nestedFuel :=
      remainingCount_lt_after_strict_progress headValid.2.1 headWindow.2
        (newArrayHead_cursor_lt_onSuccess headResult) adequate
    rcases contract.ordinary afterOpening headValid.2.1 openingAdequate with
      ⟨length, afterLength, lengthResult⟩ | ⟨failure, rejected, lengthResult⟩
    · rcases symbol_ordinary .rightParen .expression afterLength with
        ⟨closing, afterClosing, closingResult⟩ | ⟨failure, rejected, closingResult⟩
      · exact Or.inl ⟨{
            span := SourceSpan.cover keyword.span closing.span
            value := .newArray keyword.span type length
          }, afterClosing, by
            simp only [newArrayTail, bind, lengthResult, closingResult, pure]⟩
      · exact Or.inr ⟨failure, rejected, by
          simp only [newArrayTail, bind, lengthResult, closingResult]⟩
    · exact Or.inr ⟨failure, rejected, by simp only [newArrayTail, bind, lengthResult]⟩
  · simp only [headResult]
    exact identifierExpression_invariantFreeOnValid input inputValid

theorem arrayLiteral_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    arrayLiteral nested input ≠ .invariant error := by
  intro failed
  rcases arrayLiteral_ordinary_of_elementFuel nested nestedFuel contract input
      inputValid adequate with
    ⟨expression, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

end Solcore.Syntax.Parser.ExpressionAtomInternals

/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomRecoveryTotalityProperties`
-/

/-! Production-fuel adequacy for malformed expression-atom recovery. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

/-- More fuel than remaining tokens makes atom recovery terminate. -/
theorem recoverAtomAux_exists_ok_of_remainingCount_lt
    (first : SourceSpan) :
    ∀ fuel last state, state.remainingCount < fuel →
      ∃ value final,
        recoverAtomAux first last fuel state = .ok value final := by
  intro fuel last
  induction fuel generalizing last with
  | zero =>
      intro state adequate
      omega
  | succ fuel inductionHypothesis =>
      intro state adequate
      unfold recoverAtomAux
      split
      · exact ⟨_, _, rfl⟩
      · cases advanced : state.advance? with
        | none => exact ⟨_, _, rfl⟩
        | some pair =>
            rcases pair with ⟨token, next⟩
            change ∃ value final,
              recoverAtomAux first token.span fuel next = .ok value final
            apply inductionHypothesis token.span next
            unfold State.advance? at advanced
            cases found : state.peek? with
            | none => simp [found] at advanced
            | some current =>
                simp only [found, Option.map_some] at advanced
                cases advanced
                have cursorBeforeEnd :=
                  State.cursor_lt_endIndex_of_peek?_eq_some found
                simp only [State.remainingCount] at adequate ⊢
                omega

/-- The production recovery fuel is always adequate. -/
theorem recoverAtomAux_production_exists_ok
    (first last : SourceSpan) (state : State) :
    ∃ value final,
      recoverAtomAux first last (state.remainingCount + 1) state =
        .ok value final :=
  recoverAtomAux_exists_ok_of_remainingCount_lt first
    (state.remainingCount + 1) last state (by omega)

theorem recoverAtomAux_ne_invariant_of_remainingCount_lt
    (first last : SourceSpan) (fuel : Nat) (state : State)
    (adequate : state.remainingCount < fuel)
    (error : ParserInvariantError) :
    recoverAtomAux first last fuel state ≠ .invariant error := by
  intro failed
  rcases recoverAtomAux_exists_ok_of_remainingCount_lt first fuel last state
      adequate with ⟨value, final, result⟩
  rw [result] at failed
  contradiction

/-- Complete atom recovery has an ordinary result on every input. -/
theorem recoverAtom_ordinary : Parser.Ordinary recoverAtom := by
  intro input
  unfold recoverAtom
  cases advanced : input.advance? with
  | none => exact Or.inr ⟨_, _, rfl⟩
  | some pair =>
      rcases pair with ⟨token, next⟩
      exact Or.inl (recoverAtomAux_production_exists_ok
        token.span token.span next)

theorem recoverAtom_invariantFreeOnValid :
    Parser.InvariantFreeOnValid recoverAtom :=
  recoverAtom_ordinary.invariantFreeOnValid

theorem recoverAtom_ne_invariant (input : State)
    (error : ParserInvariantError) :
    recoverAtom input ≠ .invariant error :=
  recoverAtom_ordinary.ne_invariant input error

end Solcore.Syntax.Parser.ExpressionAtomInternals

/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomTupleTotalityProperties`
-/

/-! Fuel-aware totality for grouped expressions and expression tuples. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

/-- Closing a grouped expression or tuple is invariant-free on valid input. -/
theorem closeTuple_invariantFreeOnValid (opening : Token)
    (elementsRev : List Expr) :
    Parser.InvariantFreeOnValid (closeTuple opening elementsRev) := by
  unfold closeTuple
  apply Parser.bind_invariantFreeOnValid
    (symbol_validFor .rightParen .expression)
    (symbol_ordinary .rightParen .expression).invariantFreeOnValid
  intro closing
  cases elementsRev with
  | nil => exact Parser.pure_invariantFreeOnValid _
  | cons only tail =>
      cases tail <;> exact Parser.pure_invariantFreeOnValid _

/--
The tuple-tail loop is ordinary when its own loop fuel and the nested parser's
fixed recursive-fuel bound are both adequate.
-/
theorem tupleTail_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (opening : Token) :
    ∀ loopFuel elementsRev input,
      input.ValidFor → input.remainingCount < loopFuel →
      input.remainingCount < nestedFuel + 1 →
      (∃ value next,
        tupleTail nested opening loopFuel elementsRev input = .ok value next) ∨
      (∃ failure next,
        tupleTail nested opening loopFuel elementsRev input =
          .reject failure next) := by
  intro loopFuel
  induction loopFuel with
  | zero =>
      intro elementsRev input inputValid loopAdequate nestedAdequate
      omega
  | succ loopFuel inductionHypothesis =>
      intro elementsRev input inputValid loopAdequate nestedAdequate
      unfold tupleTail
      cases commaResult : symbol .comma .expression input with
      | invariant error =>
          exact False.elim
            (symbol_ne_invariant .comma .expression input error commaResult)
      | reject failure rejected => exact Or.inr ⟨failure, rejected, rfl⟩
      | ok comma afterComma =>
          have commaValid := symbol_validFor .comma .expression input inputValid
          rw [commaResult] at commaValid
          have commaWindow := symbol_preservesTokenWindow .comma .expression input
          rw [commaResult] at commaWindow
          have commaProgress : input.cursor < afterComma.cursor :=
            acceptToken_cursor_lt_onSuccess (.symbol .comma) .expression
              (· == .symbol .comma) commaResult
          have afterCommaNestedAdequate :
              afterComma.remainingCount < nestedFuel :=
            remainingCount_lt_after_strict_progress commaValid.2.1
              commaWindow.2 commaProgress nestedAdequate
          simp only
          split
          · exact closeTuple_invariantFreeOnValid opening elementsRev
              afterComma commaValid.2.1
          · cases nestedResult : nested afterComma with
            | invariant error =>
                exact False.elim (contract.ne_invariant afterComma
                  commaValid.2.1 afterCommaNestedAdequate error nestedResult)
            | reject failure rejected =>
                exact Or.inr ⟨failure, rejected, rfl⟩
            | ok value next =>
                have valueValid := contract.validFor afterComma commaValid.2.1
                rw [nestedResult] at valueValid
                have valueWindow := contract.preservesTokenWindow afterComma
                rw [nestedResult] at valueWindow
                have valueProgress := contract.cursorLtOnSuccess nestedResult
                dsimp only
                split
                · split
                  · have nextWindow : next.window = input.window :=
                      valueWindow.2.trans commaWindow.2
                    have nextLoopAdequate :
                        next.remainingCount < loopFuel :=
                      remainingCount_lt_after_strict_progress valueValid.2.1
                        nextWindow (Nat.lt_trans commaProgress valueProgress)
                        (by simpa [Nat.succ_eq_add_one] using loopAdequate)
                    have nextNestedAdequate :
                        next.remainingCount < nestedFuel + 1 := by
                      have preserved : next.remainingCount < nestedFuel :=
                        remainingCount_lt_of_cursor_le valueWindow.2
                          (Nat.le_of_lt valueProgress)
                          afterCommaNestedAdequate
                      omega
                    exact inductionHypothesis (value :: elementsRev) next
                      valueValid.2.1 nextLoopAdequate nextNestedAdequate
                  · exact closeTuple_invariantFreeOnValid opening
                      (value :: elementsRev) next valueValid.2.1
                · omega

theorem tupleTail_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (opening : Token) (loopFuel : Nat) (elementsRev : List Expr)
    (input : State) (inputValid : input.ValidFor)
    (loopAdequate : input.remainingCount < loopFuel)
    (nestedAdequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    tupleTail nested opening loopFuel elementsRev input ≠ .invariant error := by
  intro failed
  rcases tupleTail_ordinary_of_elementFuel nested nestedFuel contract opening
      loopFuel elementsRev input inputValid loopAdequate nestedAdequate with
    ⟨value, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

/-- The production tuple-loop fuel is adequate on every valid bounded input. -/
theorem tupleTail_production_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (opening : Token) (elementsRev : List Expr)
    (input : State) (inputValid : input.ValidFor)
    (nestedAdequate : input.remainingCount < nestedFuel + 1) :
    (∃ value next,
      tupleTail nested opening (input.remainingCount + 1) elementsRev input =
        .ok value next) ∨
    (∃ failure next,
      tupleTail nested opening (input.remainingCount + 1) elementsRev input =
        .reject failure next) :=
  tupleTail_ordinary_of_elementFuel nested nestedFuel contract opening
    (input.remainingCount + 1) elementsRev input inputValid (by omega)
      nestedAdequate

theorem tupleTail_production_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (opening : Token) (elementsRev : List Expr)
    (input : State) (inputValid : input.ValidFor)
    (nestedAdequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    tupleTail nested opening (input.remainingCount + 1) elementsRev input ≠
      .invariant error :=
  tupleTail_ne_invariant_of_elementFuel nested nestedFuel contract opening
    (input.remainingCount + 1) elementsRev input inputValid (by omega)
      nestedAdequate error

/--
Parenthesized parsing is ordinary with one fuel unit beyond its nested parser.
The opening parenthesis spends that unit before the first nested invocation.
-/
theorem parenthesized_ordinary_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ value next, parenthesized nested input = .ok value next) ∨
      (∃ failure next,
        parenthesized nested input = .reject failure next) := by
  unfold parenthesized
  cases openingResult : symbol .leftParen .expression input with
  | invariant error =>
      exact False.elim
        (symbol_ne_invariant .leftParen .expression input error openingResult)
  | reject failure rejected => exact Or.inr ⟨failure, rejected, rfl⟩
  | ok opening afterOpening =>
      have openingValid := symbol_validFor .leftParen .expression input inputValid
      rw [openingResult] at openingValid
      have openingWindow :=
        symbol_preservesTokenWindow .leftParen .expression input
      rw [openingResult] at openingWindow
      have openingProgress : input.cursor < afterOpening.cursor :=
        acceptToken_cursor_lt_onSuccess (.symbol .leftParen) .expression
          (· == .symbol .leftParen) openingResult
      have afterOpeningAdequate :
          afterOpening.remainingCount < nestedFuel :=
        remainingCount_lt_after_strict_progress openingValid.2.1
          openingWindow.2 openingProgress adequate
      simp only
      split
      · exact closeTuple_invariantFreeOnValid opening [] afterOpening
          openingValid.2.1
      · cases nestedResult : nested afterOpening with
        | invariant error =>
            exact False.elim (contract.ne_invariant afterOpening
              openingValid.2.1 afterOpeningAdequate error nestedResult)
        | reject failure rejected => exact Or.inr ⟨failure, rejected, rfl⟩
        | ok first next =>
            have firstValid := contract.validFor afterOpening openingValid.2.1
            rw [nestedResult] at firstValid
            have firstWindow := contract.preservesTokenWindow afterOpening
            rw [nestedResult] at firstWindow
            have firstProgress := contract.cursorLtOnSuccess nestedResult
            dsimp only
            split
            · omega
            · split
              · have nextAdequate :
                    next.remainingCount < nestedFuel + 1 := by
                  have preserved : next.remainingCount < nestedFuel :=
                    remainingCount_lt_of_cursor_le firstWindow.2
                      (Nat.le_of_lt firstProgress) afterOpeningAdequate
                  omega
                exact tupleTail_production_ordinary_of_elementFuel nested
                  nestedFuel contract opening [first] next firstValid.2.1
                    nextAdequate
              · exact closeTuple_invariantFreeOnValid opening [first] next
                  firstValid.2.1

theorem parenthesized_ne_invariant_of_elementFuel
    (nested : Parser Expr) (nestedFuel : Nat)
    (contract : FuelElementTotalityContract nested nestedFuel)
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    parenthesized nested input ≠ .invariant error := by
  intro failed
  rcases parenthesized_ordinary_of_elementFuel nested nestedFuel contract input
      inputValid adequate with
    ⟨value, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

end Solcore.Syntax.Parser.ExpressionAtomInternals

/-!
## Consolidated module: `Solcore.Syntax.Parser.Expression.AtomCoreTotalityProperties`
-/

/-! Fuel-aware totality for expression-atom dispatch and recovery. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

theorem expressionAtomCore_ordinary_of_elementFuel
    (nested : Parser Expr) (block : Parser Block) (nestedFuel : Nat)
    (nestedContract : FuelElementTotalityContract nested nestedFuel)
    (lambdaFree : Parser.InvariantFreeOnValid (lambdaExpression block))
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ expression next,
      expressionAtomCore nested block input = .ok expression next) ∨
    (∃ failure next,
      expressionAtomCore nested block input = .reject failure next) := by
  unfold expressionAtomCore
  split
  · exact literalExpression_invariantFreeOnValid input inputValid
  · split
    · exact nameAtom_ordinary_of_elementFuel nested nestedFuel nestedContract input
        inputValid adequate
    · split
      · exact dotConstructor_ordinary_of_elementFuel nested nestedFuel
          nestedContract input inputValid adequate
      · split
        · exact proxyExpression_invariantFreeOnValid input inputValid
        · split
          · exact parenthesized_ordinary_of_elementFuel nested nestedFuel
              nestedContract input inputValid adequate
          · split
            · exact arrayLiteral_ordinary_of_elementFuel nested nestedFuel
                nestedContract input inputValid adequate
            · split
              · exact lambdaFree input inputValid
              · exact Parser.rejectAt_invariantFreeOnValid
                  { head := .expression, tail := [] } .expression
                    input inputValid

theorem expressionAtomCore_ne_invariant_of_elementFuel
    (nested : Parser Expr) (block : Parser Block) (nestedFuel : Nat)
    (nestedContract : FuelElementTotalityContract nested nestedFuel)
    (lambdaFree : Parser.InvariantFreeOnValid (lambdaExpression block))
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    expressionAtomCore nested block input ≠ .invariant error := by
  intro failed
  rcases expressionAtomCore_ordinary_of_elementFuel nested block nestedFuel
      nestedContract lambdaFree input inputValid adequate with
    ⟨expression, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

/-- Recovery adds no invariant after an ordinary atom-core rejection. -/
theorem expressionAtom_ordinary_of_elementFuel
    (nested : Parser Expr) (block : Parser Block) (nestedFuel : Nat)
    (nestedContract : FuelElementTotalityContract nested nestedFuel)
    (lambdaFree : Parser.InvariantFreeOnValid (lambdaExpression block))
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1) :
    (∃ expression next,
      expressionAtom nested block input = .ok expression next) ∨
    (∃ failure next,
      expressionAtom nested block input = .reject failure next) := by
  rcases expressionAtomCore_ordinary_of_elementFuel nested block nestedFuel
      nestedContract lambdaFree input inputValid adequate with
    ⟨value, next, coreResult⟩ | ⟨failure, failedState, coreResult⟩
  · exact Or.inl ⟨value, next, by
      simp only [expressionAtom, coreResult]⟩
  · let rewound := { failedState with cursor := input.cursor }
    by_cases boundary : isAtomBoundary rewound
    · exact Or.inr ⟨failure, rewound, by
        simp only [expressionAtom, coreResult, rewound, boundary, ↓reduceIte]⟩
    · have boundaryFalse : isAtomBoundary rewound = false := by
        cases found : isAtomBoundary rewound with
        | false => rfl
        | true => exact False.elim (boundary found)
      rcases recoverAtom_ordinary
          (rewound.emit failure.toDiagnostic) with
        ⟨recovered, final, recoveryResult⟩ |
        ⟨recoveryFailure, rejected, recoveryResult⟩
      · exact Or.inl ⟨recovered, final, by
          simp only [expressionAtom, coreResult, rewound, boundaryFalse,
            Bool.false_eq_true, ↓reduceIte, recoveryResult]⟩
      · exact Or.inr ⟨recoveryFailure, rejected, by
          simp only [expressionAtom, coreResult, rewound, boundaryFalse,
            Bool.false_eq_true, ↓reduceIte, recoveryResult]⟩

theorem expressionAtom_ne_invariant_of_elementFuel
    (nested : Parser Expr) (block : Parser Block) (nestedFuel : Nat)
    (nestedContract : FuelElementTotalityContract nested nestedFuel)
    (lambdaFree : Parser.InvariantFreeOnValid (lambdaExpression block))
    (input : State) (inputValid : input.ValidFor)
    (adequate : input.remainingCount < nestedFuel + 1)
    (error : ParserInvariantError) :
    expressionAtom nested block input ≠ .invariant error := by
  intro failed
  rcases expressionAtom_ordinary_of_elementFuel nested block nestedFuel
      nestedContract lambdaFree input inputValid adequate with
    ⟨expression, next, result⟩ | ⟨failure, next, result⟩ <;>
    rw [result] at failed <;> contradiction

end Solcore.Syntax.Parser.ExpressionAtomInternals
end

section
-- leanmerge: from Solcore.Syntax.Parser.CoreExpressionAtomRecoveryOrdinarySoundnessProperties
/-! Exact ordinary-outcome reflection for Core expression-atom recovery. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

private theorem isSymbol_eq_true_of_tokenAt (value : Symbol)
    {input : State} {span : SourceSpan}
    (token : DeclarativeGrammar.TokenAt input.tokens input.window.endIndex
      input.cursor { span, value := .symbol value }) :
    isSymbol input value = true := by
  unfold isSymbol State.peekKind? State.peek?
  simp only [token.1, ↓reduceIte, token.2, Option.map_some]
  cases value <;> rfl

private theorem isKeyword_eq_true_of_tokenAt (value : HardKeyword)
    {input : State} {span : SourceSpan}
    (token : DeclarativeGrammar.TokenAt input.tokens input.window.endIndex
      input.cursor { span, value := .keyword value }) :
    isKeyword input value = true := by
  unfold isKeyword State.peekKind? State.peek?
  simp only [token.1, ↓reduceIte, token.2, Option.map_some]
  change instBEqTokenKind.beq (.keyword value) (.keyword value) = true
  simp only [instBEqTokenKind.beq]
  change instBEqHardKeyword.beq value value = true
  unfold instBEqHardKeyword.beq
  cases value <;> rfl

private theorem tokenAt_of_isSymbol_eq_true (value : Symbol)
    {input : State} (present : isSymbol input value = true) :
    ∃ span, DeclarativeGrammar.TokenAt input.tokens input.window.endIndex
      input.cursor { span, value := .symbol value } := by
  rcases symbol_eq_ok_of_isSymbol_eq_true value .expression present with
    ⟨token, parsed⟩
  exact ⟨token.span, (symbol_ok_tokenAt value .expression parsed).1⟩

private theorem tokenAt_of_isKeyword_eq_true (value : HardKeyword)
    {input : State} (present : isKeyword input value = true) :
    ∃ span, DeclarativeGrammar.TokenAt input.tokens input.window.endIndex
      input.cursor { span, value := .keyword value } := by
  unfold isKeyword State.peekKind? at present
  cases found : input.peek? with
  | none => simp [found] at present
  | some token =>
      simp only [found, Option.map_some] at present
      change (token.value == .keyword value) = true at present
      have parsed : keyword value .expression input =
          .ok token { input with cursor := input.cursor + 1 } := by
        unfold keyword acceptToken
        simp only [found, present, ↓reduceIte]
      exact ⟨token.span, (keyword_ok_tokenAt value .expression parsed).1⟩

namespace ExpressionAtomInternals

/-- A true executable boundary guard gives its exact declarative stop. -/
theorem expressionAtomRecoveryStops_of_isAtomBoundary
    (input : State) (boundary : isAtomBoundary input = true) :
    DeclarativeGrammar.ExpressionAtomRecoveryStops
      input.declarativeRemainder input.declarativeRemainder := by
  by_cases atEnd : input.window.endIndex ≤ input.cursor
  · exact .windowEnd atEnd
  · have atEndFalse : input.atEnd = false := by
      unfold State.atEnd
      exact decide_eq_false atEnd
    by_cases semicolon : isSymbol input .semicolon = true
    · exact .semicolon (tokenAt_of_isSymbol_eq_true .semicolon semicolon).choose_spec
    · have semicolonFalse := Bool.eq_false_iff.mpr semicolon
      by_cases comma : isSymbol input .comma = true
      · exact .comma (tokenAt_of_isSymbol_eq_true .comma comma).choose_spec
      · have commaFalse := Bool.eq_false_iff.mpr comma
        by_cases rightParen : isSymbol input .rightParen = true
        · exact .rightParen
            (tokenAt_of_isSymbol_eq_true .rightParen rightParen).choose_spec
        · have rightParenFalse := Bool.eq_false_iff.mpr rightParen
          by_cases rightBracket : isSymbol input .rightBracket = true
          · exact .rightBracket
              (tokenAt_of_isSymbol_eq_true .rightBracket rightBracket).choose_spec
          · have rightBracketFalse := Bool.eq_false_iff.mpr rightBracket
            by_cases rightBrace : isSymbol input .rightBrace = true
            · exact .rightBrace
                (tokenAt_of_isSymbol_eq_true .rightBrace rightBrace).choose_spec
            · have rightBraceFalse := Bool.eq_false_iff.mpr rightBrace
              by_cases question : isSymbol input .question = true
              · exact .question
                  (tokenAt_of_isSymbol_eq_true .question question).choose_spec
              · have questionFalse := Bool.eq_false_iff.mpr question
                by_cases colon : isSymbol input .colon = true
                · exact .colon
                    (tokenAt_of_isSymbol_eq_true .colon colon).choose_spec
                · have colonFalse := Bool.eq_false_iff.mpr colon
                  by_cases fatArrow : isSymbol input .fatArrow = true
                  · exact .fatArrow
                      (tokenAt_of_isSymbol_eq_true .fatArrow fatArrow).choose_spec
                  · have fatArrowFalse := Bool.eq_false_iff.mpr fatArrow
                    by_cases pipe : isSymbol input .pipe = true
                    · exact .pipe
                        (tokenAt_of_isSymbol_eq_true .pipe pipe).choose_spec
                    · have pipeFalse := Bool.eq_false_iff.mpr pipe
                      have elseKeyword : isKeyword input .elseKw = true := by
                        simpa [isAtomBoundary, atEndFalse, semicolonFalse,
                          commaFalse, rightParenFalse, rightBracketFalse,
                          rightBraceFalse, questionFalse, colonFalse,
                          fatArrowFalse, pipeFalse] using boundary
                      exact .elseKeyword
                        (tokenAt_of_isKeyword_eq_true .elseKw
                          elseKeyword).choose_spec

/-- Failed advancement is the exact window-end or missing-carrier stop. -/
theorem expressionAtomRecoveryStops_of_advance?_eq_none
    (input : State) (advanced : input.advance? = none) :
    DeclarativeGrammar.ExpressionAtomRecoveryStops
      input.declarativeRemainder input.declarativeRemainder := by
  by_cases atEnd : input.window.endIndex ≤ input.cursor
  · exact .windowEnd atEnd
  · have inside : input.cursor < input.window.endIndex := by omega
    apply DeclarativeGrammar.ExpressionAtomRecoveryStops.missingToken inside
    unfold State.advance? State.peek? at advanced
    simpa [State.declarativeRemainder, inside] using advanced

/-- A present non-boundary token selects continuation, never scan stop. -/
theorem no_expressionAtomRecoveryStops_of_nonBoundary_token
    {input : State} {token : Token}
    (boundary : isAtomBoundary input = false)
    (found : input.peek? = some token) :
    ¬ DeclarativeGrammar.ExpressionAtomRecoveryStops
      input.declarativeRemainder input.declarativeRemainder := by
  intro stops
  have current := tokenAt_of_peek?_eq_some found
  cases stops with
  | windowEnd atEnd =>
      exact Nat.not_lt_of_ge atEnd
        (State.cursor_lt_endIndex_of_peek?_eq_some found)
  | semicolon present =>
      have guard : isSymbol input .semicolon = true :=
        isSymbol_eq_true_of_tokenAt .semicolon (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | comma present =>
      have guard : isSymbol input .comma = true :=
        isSymbol_eq_true_of_tokenAt .comma (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | rightParen present =>
      have guard : isSymbol input .rightParen = true :=
        isSymbol_eq_true_of_tokenAt .rightParen (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | rightBracket present =>
      have guard : isSymbol input .rightBracket = true :=
        isSymbol_eq_true_of_tokenAt .rightBracket (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | rightBrace present =>
      have guard : isSymbol input .rightBrace = true :=
        isSymbol_eq_true_of_tokenAt .rightBrace (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | question present =>
      have guard : isSymbol input .question = true :=
        isSymbol_eq_true_of_tokenAt .question (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | colon present =>
      have guard : isSymbol input .colon = true :=
        isSymbol_eq_true_of_tokenAt .colon (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | fatArrow present =>
      have guard : isSymbol input .fatArrow = true :=
        isSymbol_eq_true_of_tokenAt .fatArrow (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | pipe present =>
      have guard : isSymbol input .pipe = true :=
        isSymbol_eq_true_of_tokenAt .pipe (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | elseKeyword present =>
      have guard : isKeyword input .elseKw = true :=
        isKeyword_eq_true_of_tokenAt .elseKw (by
          simpa [State.declarativeRemainder] using present)
      simp [isAtomBoundary, guard] at boundary
  | missingToken inside missing =>
      change input.tokens[input.cursor]? = none at missing
      rw [current.2] at missing
      contradiction

/-- Every successful executable auxiliary scan follows the exact relation. -/
theorem recoverAtomAux_success_ordinary_sound (first : SourceSpan) :
    ∀ fuel last input expression output,
      recoverAtomAux first last fuel input = .ok expression output →
      DeclarativeGrammar.ExpressionAtomRecoveryScanParses first last
        input.declarativeRemainder expression output.declarativeRemainder := by
  intro fuel
  induction fuel with
  | zero =>
      intro last input expression output result
      simp [recoverAtomAux] at result
  | succ fuel inductionHypothesis =>
      intro last input expression output result
      unfold recoverAtomAux at result
      by_cases boundary : isAtomBoundary input = true
      · simp only [boundary, ite_true] at result
        unfold finishRecoveredAtom at result
        cases result
        exact .stop (expressionAtomRecoveryStops_of_isAtomBoundary input boundary)
      · have boundaryFalse : isAtomBoundary input = false :=
          Bool.eq_false_iff.mpr boundary
        simp only [boundaryFalse, Bool.false_eq_true, ite_false] at result
        cases advanced : input.advance? with
        | none =>
            simp only [advanced] at result
            unfold finishRecoveredAtom at result
            cases result
            exact .stop
              (expressionAtomRecoveryStops_of_advance?_eq_none input advanced)
        | some pair =>
            rcases pair with ⟨token, next⟩
            simp only [advanced] at result
            rcases advance?_state_shape advanced with ⟨found, nextEq⟩
            have tail := inductionHypothesis token.span next expression output result
            rw [nextEq] at tail
            exact .next
              (no_expressionAtomRecoveryStops_of_nonBoundary_token
                boundaryFalse found)
              (tokenAt_of_peek?_eq_some found) tail

/-- Every successful complete executable recovery includes its first token. -/
theorem recoverAtom_success_ordinary_sound
    {input output : State} {expression : Expr}
    (result : recoverAtom input = .ok expression output) :
    DeclarativeGrammar.ExpressionAtomRecoveryParses
      input.declarativeRemainder expression output.declarativeRemainder := by
  unfold recoverAtom at result
  cases advanced : input.advance? with
  | none => simp [advanced, rejectAt] at result
  | some pair =>
      rcases pair with ⟨token, next⟩
      simp only [advanced] at result
      rcases advance?_state_shape advanced with ⟨found, nextEq⟩
      have scan := recoverAtomAux_success_ordinary_sound token.span
        (next.remainingCount + 1) token.span next expression output result
      rw [nextEq] at scan
      exact .recovered (tokenAt_of_peek?_eq_some found) scan

end ExpressionAtomInternals

end Solcore.Syntax.Parser
end

section
-- leanmerge: from Solcore.Syntax.Parser.CoreExpressionAtomRecoveryOrdinaryOutcomeSoundnessProperties
/-! Complete ordinary outcome for the standalone Core atom recovery parser. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

private theorem expressionAtomRecoveryRejects_of_advance?_eq_none
    (input : State) (advanced : input.advance? = none) :
    DeclarativeGrammar.ExpressionAtomRecoveryRejects
      input.declarativeRemainder input.declarativeRemainder := by
  by_cases atEnd : input.window.endIndex ≤ input.cursor
  · exact .windowEnd atEnd
  · have inside : input.cursor < input.window.endIndex := by omega
    apply DeclarativeGrammar.ExpressionAtomRecoveryRejects.missingToken inside
    unfold State.advance? State.peek? at advanced
    simpa [State.declarativeRemainder, inside] using advanced

/-- Every complete executable recovery rejection is its unavailable first
token, with no cursor movement. -/
theorem recoverAtom_reject_ordinary_sound
    {input rejected : State} {failure : Failure}
    (result : recoverAtom input = .reject failure rejected) :
    DeclarativeGrammar.ExpressionAtomRecoveryRejects
      input.declarativeRemainder rejected.declarativeRemainder := by
  unfold recoverAtom at result
  cases advanced : input.advance? with
  | none =>
      simp only [advanced] at result
      unfold rejectAt at result
      cases result
      exact expressionAtomRecoveryRejects_of_advance?_eq_none input advanced
  | some pair =>
      rcases pair with ⟨token, next⟩
      simp only [advanced] at result
      rcases recoverAtomAux_production_exists_ok token.span token.span next with
        ⟨expression, output, success⟩
      rw [success] at result
      contradiction

/-- Package exact ordinary success and rejection of standalone recovery. -/
theorem recoverAtom_ordinaryOutcome_sound :
    (∀ {input output : State} {expression : Expr},
      recoverAtom input = .ok expression output →
        DeclarativeGrammar.ExpressionAtomRecoveryParses
          input.declarativeRemainder expression output.declarativeRemainder) ∧
    (∀ {input rejected : State} {failure : Failure},
      recoverAtom input = .reject failure rejected →
        DeclarativeGrammar.ExpressionAtomRecoveryRejects
          input.declarativeRemainder rejected.declarativeRemainder) :=
  ⟨recoverAtom_success_ordinary_sound, recoverAtom_reject_ordinary_sound⟩

/-- Re-export deterministic standalone recovery outcomes. -/
theorem recoverAtom_ordinaryOutcomeSpec :
    DeclarativeGrammar.DeterministicOutcomeSpec
      DeclarativeGrammar.ExpressionAtomRecoveryParses
      DeclarativeGrammar.ExpressionAtomRecoveryRejects :=
  DeclarativeGrammar.expressionAtomRecoveryDeterministicOutcomeSpec

end Solcore.Syntax.Parser.ExpressionAtomInternals
end

section
-- leanmerge: from Solcore.Syntax.Parser.CoreExpressionAtomBoundaryOutcomeSoundnessProperties
/-! Executable lookahead bridges for the public Core atom recovery boundary. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser.ExpressionAtomInternals

private theorem peek?_eq_some_of_tokenAt {input : State} {token : Token}
    (present : DeclarativeGrammar.TokenAt input.tokens input.window.endIndex
      input.cursor token) : input.peek? = some token := by
  unfold State.peek?
  simp only [present.1, ↓reduceIte, present.2]

/-- A true executable pre-recovery guard gives its exact declarative
boundary. -/
theorem expressionAtomBoundaryStops_of_isAtomBoundary
    (input : State) (boundary : isAtomBoundary input = true) :
    DeclarativeGrammar.ExpressionAtomBoundaryStops
      input.declarativeRemainder := by
  have stops := expressionAtomRecoveryStops_of_isAtomBoundary input boundary
  cases stops with
  | windowEnd atEnd => exact .windowEnd atEnd
  | semicolon token => exact .semicolon token
  | comma token => exact .comma token
  | rightParen token => exact .rightParen token
  | rightBracket token => exact .rightBracket token
  | rightBrace token => exact .rightBrace token
  | question token => exact .question token
  | colon token => exact .colon token
  | fatArrow token => exact .fatArrow token
  | pipe token => exact .pipe token
  | elseKeyword token => exact .elseKeyword token
  | missingToken inside missing =>
      change input.cursor < input.window.endIndex at inside
      change input.tokens[input.cursor]? = none at missing
      have atEndFalse : input.atEnd = false := by
        unfold State.atEnd
        exact decide_eq_false (by omega)
      have found : input.peek? = none := by
        unfold State.peek?
        simp only [inside, ↓reduceIte, missing]
      simp [isAtomBoundary, atEndFalse, isSymbol, isKeyword,
        State.peekKind?, found] at boundary

/-- A false executable pre-recovery guard excludes every declarative
boundary. -/
theorem no_expressionAtomBoundaryStops_of_isAtomBoundary_eq_false
    (input : State) (boundary : isAtomBoundary input = false) :
    ¬ DeclarativeGrammar.ExpressionAtomBoundaryStops
      input.declarativeRemainder := by
  intro stops
  have recoveryStop := stops.toRecoveryStop
  cases stops with
  | windowEnd atEnd =>
      have atEndTrue : input.atEnd = true := by
        unfold State.atEnd
        exact decide_eq_true atEnd
      simp [isAtomBoundary, atEndTrue] at boundary
  | semicolon token
  | comma token
  | rightParen token
  | rightBracket token
  | rightBrace token
  | question token
  | colon token
  | fatArrow token
  | pipe token
  | elseKeyword token =>
      have found := peek?_eq_some_of_tokenAt (by
        simpa [State.declarativeRemainder] using token)
      exact no_expressionAtomRecoveryStops_of_nonBoundary_token boundary found
        recoveryStop

end Solcore.Syntax.Parser.ExpressionAtomInternals
end

section
-- leanmerge: from Solcore.Syntax.Parser.CoreExpressionAtomPublicOrdinaryOutcomeSoundnessProperties
/-!
Generic executable ordinary outcomes at the public Core atom rewind and
recovery boundary.
-/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

private theorem rewound_declarativeRemainder_eq
    (input failed : State)
    (shape : failed.tokens = input.tokens ∧ failed.window = input.window) :
    ({ failed with cursor := input.cursor } : State).declarativeRemainder =
      input.declarativeRemainder := by
  unfold State.declarativeRemainder
  simp only
  rw [shape.1, shape.2]

private theorem emitted_rewound_declarativeRemainder_eq
    (input failed : State) (diagnostic : ParseDiagnostic)
    (shape : failed.tokens = input.tokens ∧ failed.window = input.window) :
    State.declarativeRemainder
        (({ failed with cursor := input.cursor } : State).emit diagnostic) =
      input.declarativeRemainder := by
  unfold State.emit State.declarativeRemainder
  simp only
  rw [shape.1, shape.2]

private theorem coreRejectsWithPreservedWindow_of_result
    (nested : Parser Expr) (block : Parser Block)
    (coreRejects : DeclarativeGrammar.Remainder →
      DeclarativeGrammar.Remainder → Prop)
    (coreRejectSound : ∀ {input rejected : State} {failure : Failure},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .reject failure rejected →
        coreRejects input.declarativeRemainder
          rejected.declarativeRemainder)
    (coreWindow : Parser.PreservesTokenWindow
      (ExpressionAtomInternals.expressionAtomCore nested block))
    {input failed : State} {failure : Failure}
    (result : ExpressionAtomInternals.expressionAtomCore nested block input =
      .reject failure failed) :
    DeclarativeGrammar.CoreAtomRejectsWithPreservedWindow coreRejects
      input.declarativeRemainder := by
  have resultShape := coreWindow input
  rw [result] at resultShape
  have shape : failed.tokens = input.tokens ∧
      failed.window = input.window := by
    simpa only [Reply.PreservesTokenWindow] using resultShape
  exact ⟨failed.declarativeRemainder, coreRejectSound result, shape.1,
    congrArg TokenWindow.endIndex shape.2⟩

/-- Every public atom success is a direct ordinary Core success or the exact
recovery after a window-preserving Core rejection and cursor rewind. -/
theorem expressionAtom_success_ordinaryOutcome_sound
    (nested : Parser Expr) (block : Parser Block)
    (coreOrdinary : DeclarativeGrammar.Remainder → Expr →
      DeclarativeGrammar.Remainder → Prop)
    (coreRejects : DeclarativeGrammar.Remainder →
      DeclarativeGrammar.Remainder → Prop)
    (coreSuccessSound : ∀ {input output : State} {expression : Expr},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .ok expression output →
        coreOrdinary input.declarativeRemainder expression
          output.declarativeRemainder)
    (coreRejectSound : ∀ {input rejected : State} {failure : Failure},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .reject failure rejected →
        coreRejects input.declarativeRemainder
          rejected.declarativeRemainder)
    (coreWindow : Parser.PreservesTokenWindow
      (ExpressionAtomInternals.expressionAtomCore nested block))
    {input output : State} {expression : Expr}
    (result : expressionAtom nested block input = .ok expression output) :
    DeclarativeGrammar.ExpressionAtomOrdinaryParses coreOrdinary coreRejects
      input.declarativeRemainder expression output.declarativeRemainder := by
  unfold expressionAtom at result
  cases coreResult : ExpressionAtomInternals.expressionAtomCore nested block
      input with
  | ok coreExpression afterCore =>
      simp only [coreResult] at result
      cases result
      exact .core (coreSuccessSound coreResult)
  | invariant error => simp [coreResult] at result
  | reject failure failed =>
      simp only [coreResult] at result
      have resultShape := coreWindow input
      rw [coreResult] at resultShape
      have shape : failed.tokens = input.tokens ∧
          failed.window = input.window := by
        simpa only [Reply.PreservesTokenWindow] using resultShape
      let rewound : State := { failed with cursor := input.cursor }
      have rewoundEq : rewound.declarativeRemainder =
          input.declarativeRemainder := by
        simpa only [rewound] using
          rewound_declarativeRemainder_eq input failed shape
      have emittedEq : (rewound.emit failure.toDiagnostic).declarativeRemainder
          = input.declarativeRemainder := by
        simpa only [rewound] using
          emitted_rewound_declarativeRemainder_eq input failed
            failure.toDiagnostic shape
      have coreRejected := coreRejectsWithPreservedWindow_of_result nested
        block coreRejects coreRejectSound coreWindow coreResult
      change (if ExpressionAtomInternals.isAtomBoundary rewound then
          .reject failure rewound
        else ExpressionAtomInternals.recoverAtom
          (rewound.emit failure.toDiagnostic)) = .ok expression output
        at result
      by_cases boundary : ExpressionAtomInternals.isAtomBoundary rewound = true
      · simp [boundary] at result
      · have boundaryFalse : ExpressionAtomInternals.isAtomBoundary rewound =
            false := Bool.eq_false_iff.mpr boundary
        simp only [boundaryFalse, Bool.false_eq_true, ite_false] at result
        have continues :=
          ExpressionAtomInternals.no_expressionAtomBoundaryStops_of_isAtomBoundary_eq_false
            rewound boundaryFalse
        rw [rewoundEq] at continues
        have recovered :=
          ExpressionAtomInternals.recoverAtom_success_ordinary_sound result
        rw [emittedEq] at recovered
        exact .recovered coreRejected continues recovered

/-- Every public atom rejection is the exact rewound boundary or standalone
recovery rejection after a window-preserving Core rejection. -/
theorem expressionAtom_reject_ordinaryOutcome_sound
    (nested : Parser Expr) (block : Parser Block)
    (coreRejects : DeclarativeGrammar.Remainder →
      DeclarativeGrammar.Remainder → Prop)
    (coreRejectSound : ∀ {input rejected : State} {failure : Failure},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .reject failure rejected →
        coreRejects input.declarativeRemainder
          rejected.declarativeRemainder)
    (coreWindow : Parser.PreservesTokenWindow
      (ExpressionAtomInternals.expressionAtomCore nested block))
    {input rejected : State} {failure : Failure}
    (result : expressionAtom nested block input = .reject failure rejected) :
    DeclarativeGrammar.ExpressionAtomRejects coreRejects
      input.declarativeRemainder rejected.declarativeRemainder := by
  unfold expressionAtom at result
  cases coreResult : ExpressionAtomInternals.expressionAtomCore nested block
      input with
  | ok expression output => simp [coreResult] at result
  | invariant error => simp [coreResult] at result
  | reject coreFailure failed =>
      simp only [coreResult] at result
      have resultShape := coreWindow input
      rw [coreResult] at resultShape
      have shape : failed.tokens = input.tokens ∧
          failed.window = input.window := by
        simpa only [Reply.PreservesTokenWindow] using resultShape
      let rewound : State := { failed with cursor := input.cursor }
      have rewoundEq : rewound.declarativeRemainder =
          input.declarativeRemainder := by
        simpa only [rewound] using
          rewound_declarativeRemainder_eq input failed shape
      have emittedEq :
          (rewound.emit coreFailure.toDiagnostic).declarativeRemainder =
            input.declarativeRemainder := by
        simpa only [rewound] using
          emitted_rewound_declarativeRemainder_eq input failed
            coreFailure.toDiagnostic shape
      have coreRejected := coreRejectsWithPreservedWindow_of_result nested
        block coreRejects coreRejectSound coreWindow coreResult
      change (if ExpressionAtomInternals.isAtomBoundary rewound then
          .reject coreFailure rewound
        else ExpressionAtomInternals.recoverAtom
          (rewound.emit coreFailure.toDiagnostic)) = .reject failure rejected
        at result
      by_cases boundary : ExpressionAtomInternals.isAtomBoundary rewound = true
      · simp only [boundary, ite_true] at result
        have rejectedEq : rewound = rejected := by
          injection result
        subst rejected
        have stops :=
          ExpressionAtomInternals.expressionAtomBoundaryStops_of_isAtomBoundary
            rewound boundary
        rw [rewoundEq] at stops
        simpa only [rewoundEq] using
          DeclarativeGrammar.ExpressionAtomRejects.boundary coreRejected stops
      · have boundaryFalse : ExpressionAtomInternals.isAtomBoundary rewound =
            false := Bool.eq_false_iff.mpr boundary
        simp only [boundaryFalse, Bool.false_eq_true, ite_false] at result
        have continues :=
          ExpressionAtomInternals.no_expressionAtomBoundaryStops_of_isAtomBoundary_eq_false
            rewound boundaryFalse
        rw [rewoundEq] at continues
        have recoveryRejected :=
          ExpressionAtomInternals.recoverAtom_reject_ordinary_sound result
        rw [emittedEq] at recoveryRejected
        exact .recovery coreRejected continues recoveryRejected

/-- Package both public atom outcomes over one supplied Core bridge. -/
theorem expressionAtom_ordinaryOutcome_sound
    (nested : Parser Expr) (block : Parser Block)
    (coreOrdinary : DeclarativeGrammar.Remainder → Expr →
      DeclarativeGrammar.Remainder → Prop)
    (coreRejects : DeclarativeGrammar.Remainder →
      DeclarativeGrammar.Remainder → Prop)
    (coreSuccessSound : ∀ {input output : State} {expression : Expr},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .ok expression output →
        coreOrdinary input.declarativeRemainder expression
          output.declarativeRemainder)
    (coreRejectSound : ∀ {input rejected : State} {failure : Failure},
      ExpressionAtomInternals.expressionAtomCore nested block input =
          .reject failure rejected →
        coreRejects input.declarativeRemainder
          rejected.declarativeRemainder)
    (coreWindow : Parser.PreservesTokenWindow
      (ExpressionAtomInternals.expressionAtomCore nested block)) :
    (∀ {input output : State} {expression : Expr},
      expressionAtom nested block input = .ok expression output →
        DeclarativeGrammar.ExpressionAtomOrdinaryParses coreOrdinary
          coreRejects input.declarativeRemainder expression
            output.declarativeRemainder) ∧
    (∀ {input rejected : State} {failure : Failure},
      expressionAtom nested block input = .reject failure rejected →
        DeclarativeGrammar.ExpressionAtomRejects coreRejects
          input.declarativeRemainder rejected.declarativeRemainder) :=
  ⟨expressionAtom_success_ordinaryOutcome_sound nested block coreOrdinary
      coreRejects coreSuccessSound coreRejectSound coreWindow,
    expressionAtom_reject_ordinaryOutcome_sound nested block coreRejects
      coreRejectSound coreWindow⟩

/-- Lift a deterministic Core contract through the public executable atom
relations. -/
theorem expressionAtom_ordinaryOutcomeSpec
    {coreOrdinary : DeclarativeGrammar.Remainder → Expr →
      DeclarativeGrammar.Remainder → Prop}
    {coreRejects : DeclarativeGrammar.Remainder →
      DeclarativeGrammar.Remainder → Prop}
    (coreOutcomes : DeclarativeGrammar.DeterministicOutcomeSpec coreOrdinary
      coreRejects) :
    DeclarativeGrammar.DeterministicOutcomeSpec
      (DeclarativeGrammar.ExpressionAtomOrdinaryParses coreOrdinary
        coreRejects)
      (DeclarativeGrammar.ExpressionAtomRejects coreRejects) :=
  DeclarativeGrammar.expressionAtomDeterministicOutcomeSpec coreOutcomes

end Solcore.Syntax.Parser
end
