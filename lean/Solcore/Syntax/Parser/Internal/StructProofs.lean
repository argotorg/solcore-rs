import Solcore.Syntax.Parser.Declarations
import Solcore.Syntax.Parser.Internal.ParameterSoundness
import Solcore.Syntax.Parser.Internal.TypeBasics
import Solcore.Syntax.Validity
import Solcore.Syntax.Parser.Internal.DelimitedSoundness
import Solcore.Syntax.Parser.Internal.TypeSoundness
import Solcore.Syntax.Grammar.Declarations
import Solcore.Syntax.Parser.Internal.SignatureSoundness
import Solcore.Syntax.Internal.DeclarationExactness
import Solcore.Syntax.Parser.Internal.TypeTotality
import Solcore.Syntax.Parser.Internal.DelimitedTotality

/-!
Proofs about the parser of struct declarations, which stand for one-constructor enums
(`Syntax.structDeclOf`): soundness against the ordinary and the exact grammar, exact outcomes,
token-window and cursor laws, source validity, totality and diagnostic reflection.
-/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

private theorem structBind_ok_components {α β : Type} {first : Parser α}
    {next : α → Parser β} {input final : State} {value : β}
    (parsed : (first >>= next) input = .ok value final) :
    ∃ firstValue afterFirst, first input = .ok firstValue afterFirst ∧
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

private theorem struct_contextual_reject_tokenKindAbsentAt
    (value : ContextualKeyword) (context : ParseContext)
    {input rejected : State} {failure : Failure}
    (result : contextual value context input = .reject failure rejected) :
    DeclarativeGrammar.TokenKindAbsentAt input.tokens input.window.endIndex
      input.cursor (.identifier value.spelling) := by
  by_cases present : isContextual input value = true
  · rcases contextual_eq_ok_of_isContextual_eq_true value context present
      with ⟨token, parsed⟩
    rw [parsed] at result
    contradiction
  · exact contextualAbsentAt_of_isContextual_eq_false value
      (Bool.eq_false_iff.mpr present)

private theorem struct_contextual_reject_state_eq
    (value : ContextualKeyword) (context : ParseContext)
    {input rejected : State} {failure : Failure}
    (result : contextual value context input = .reject failure rejected) :
    rejected = input :=
  acceptToken_reject_state_shape (.contextual value) context
    (·.isContextual value) result

namespace StructInternals

/-! ## Ordinary outcomes of one field -/

/-- Every executable struct-field rejection records its first rejecting stage among the name,
the colon, the type and the semicolon. -/
theorem structField_reject_ordinaryOutcome_sound
    {input rejected : State} {failure : Failure}
    (result : structField input = .reject failure rejected) :
    DeclarativeGrammar.StructFieldRejects input.declarativeRemainder
      rejected.declarativeRemainder := by
  unfold structField at result
  cases nameResult : identifier .topItem input with
  | invariant error => simp [bind, nameResult] at result
  | reject nameFailure nameRejected =>
      simp only [bind, nameResult] at result
      cases result
      exact .nameRejected (identifier_reject_sound .topItem nameResult)
  | ok name afterName =>
      simp only [bind, nameResult] at result
      have nameParsed := identifier_success_sound .topItem nameResult
      cases colonResult : symbol .colon .topItem afterName with
      | invariant error => simp [colonResult] at result
      | reject colonFailure colonRejected =>
          have colonRejectedEq := symbol_reject_state_eq .colon .topItem colonResult
          subst colonRejected
          simp only [colonResult] at result
          cases result
          exact .colonMissing nameParsed
            (symbol_reject_tokenKindAbsentAt .colon .topItem colonResult)
      | ok colon afterColon =>
          simp only [colonResult] at result
          have colonParsed := symbol_success_exactTokenParses .colon .topItem colonResult
          cases typeResult : typeExpr afterColon with
          | invariant error => simp [typeResult] at result
          | reject typeFailure typeRejected =>
              simp only [typeResult] at result
              cases result
              exact .typeRejected colon.span nameParsed colonParsed
                (typeExpr_reject_sound typeResult)
          | ok type afterType =>
              simp only [typeResult] at result
              have typeParsed := typeExpr_success_sound typeResult
              cases semicolonResult : symbol .semicolon .topItem afterType with
              | invariant error => simp [semicolonResult] at result
              | ok semicolon output => simp [semicolonResult, pure] at result
              | reject semicolonFailure semicolonRejected =>
                  have semicolonRejectedEq := symbol_reject_state_eq .semicolon .topItem
                    semicolonResult
                  subst semicolonRejected
                  simp only [semicolonResult] at result
                  cases result
                  exact .semicolonMissing colon.span nameParsed colonParsed typeParsed
                    (symbol_reject_tokenKindAbsentAt .semicolon .topItem semicolonResult)

/-- Every executable struct field records its name, colon, type, semicolon and remainder. -/
theorem structField_success_ordinaryOutcome_sound
    {input output : State} {field : Identifier × TypeExpr}
    (result : structField input = .ok field output) :
    DeclarativeGrammar.StructFieldOrdinaryParses input.declarativeRemainder field
      output.declarativeRemainder := by
  unfold structField at result
  rcases structBind_ok_components result with ⟨name, afterName, nameResult, rest⟩
  rcases structBind_ok_components rest with ⟨colon, afterColon, colonResult, rest⟩
  rcases structBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨semicolon, afterSemicolon, semicolonResult, finished⟩
  cases finished
  exact .parsed colon.span semicolon.span (identifier_success_sound .topItem nameResult)
    (symbol_success_exactTokenParses .colon .topItem colonResult)
    (typeExpr_success_sound typeResult)
    (symbol_success_exactTokenParses .semicolon .topItem semicolonResult)

/-- Package executable struct-field success and exact rejection. -/
theorem structField_ordinaryOutcome_sound :
    (∀ {input output : State} {field : Identifier × TypeExpr},
      structField input = .ok field output →
        DeclarativeGrammar.StructFieldOrdinaryParses input.declarativeRemainder field
          output.declarativeRemainder) ∧
    (∀ {input rejected : State} {failure : Failure},
      structField input = .reject failure rejected →
        DeclarativeGrammar.StructFieldRejects input.declarativeRemainder
          rejected.declarativeRemainder) :=
  ⟨structField_success_ordinaryOutcome_sound, structField_reject_ordinaryOutcome_sound⟩

/-- Re-export deterministic and exclusive struct-field outcomes. -/
theorem structField_ordinaryOutcomeSpec :
    DeclarativeGrammar.DeterministicOutcomeSpec
      DeclarativeGrammar.StructFieldOrdinaryParses
      DeclarativeGrammar.StructFieldRejects :=
  DeclarativeGrammar.structFieldDeterministicOutcomeSpec

/-- Re-export exact struct-field outcomes. -/
theorem structField_exactOutcomeSpec :
    DeclarativeGrammar.ExactDeterministicOutcomeSpec
      DeclarativeGrammar.StructFieldOrdinaryParses
      DeclarativeGrammar.StructFieldRejects :=
  DeclarativeGrammar.structFieldExactOutcomeSpec

/-- Two successful struct fields have the same name, type and declarative remainder. -/
theorem structField_success_result_unique
    {input leftOutput rightOutput : State} {left right : Identifier × TypeExpr}
    (leftResult : structField input = .ok left leftOutput)
    (rightResult : structField input = .ok right rightOutput) :
    left = right ∧
      leftOutput.declarativeRemainder = rightOutput.declarativeRemainder :=
  DeclarativeGrammar.StructFieldOrdinaryParses.result_unique
    (structField_success_ordinaryOutcome_sound leftResult)
    (structField_success_ordinaryOutcome_sound rightResult)

/-- Two struct-field rejections have the same declarative endpoint. -/
theorem structField_reject_output_unique
    {input leftOutput rightOutput : State}
    {leftFailure rightFailure : Failure}
    (leftResult : structField input = .reject leftFailure leftOutput)
    (rightResult : structField input = .reject rightFailure rightOutput) :
    leftOutput.declarativeRemainder = rightOutput.declarativeRemainder :=
  DeclarativeGrammar.StructFieldRejects.output_unique
    (structField_reject_ordinaryOutcome_sound leftResult)
    (structField_reject_ordinaryOutcome_sound rightResult)

/-! ## Ordinary outcomes of the body -/

private theorem structFields_reject_ordinaryOutcome_sound (opening : Token) :
    ∀ fuel fieldsRev input failure rejected,
      structFields opening fuel fieldsRev input = .reject failure rejected →
      DeclarativeGrammar.StructFieldTailRejects
        input.declarativeRemainder rejected.declarativeRemainder := by
  intro fuel
  induction fuel with
  | zero =>
      intro fieldsRev input failure rejected result
      simp [structFields] at result
  | succ fuel inductionHypothesis =>
      intro fieldsRev input failure rejected result
      unfold structFields at result
      cases closingPresent : isSymbol input .rightBrace with
      | true =>
          simp only [closingPresent, ite_true] at result
          rcases symbol_eq_ok_of_isSymbol_eq_true .rightBrace .topItem
              closingPresent with ⟨closing, closingResult⟩
          unfold closeStructBody at result
          simp [bind, closingResult, pure] at result
      | false =>
          simp only [closingPresent, Bool.false_eq_true, ite_false] at result
          cases fieldResult : structField input with
          | invariant error => simp [fieldResult] at result
          | reject fieldFailure fieldRejected =>
              simp only [fieldResult] at result
              cases result
              exact .fieldRejected
                (symbolAbsentAt_of_isSymbol_eq_false .rightBrace closingPresent)
                (structField_reject_ordinaryOutcome_sound fieldResult)
          | ok field afterField =>
              simp only [fieldResult] at result
              by_cases progress : afterField.cursor > input.cursor
              · simp only [progress, ite_true] at result
                exact .laterRejected
                  (symbolAbsentAt_of_isSymbol_eq_false .rightBrace closingPresent)
                  (structField_success_ordinaryOutcome_sound fieldResult)
                  progress
                  (inductionHypothesis (field :: fieldsRev) afterField failure rejected
                    result)
              · simp [progress] at result

/-- Every executable struct-body rejection records opening failure or the exact first rejection
of its prioritized field loop. -/
theorem structBody_reject_ordinaryOutcome_sound
    {input rejected : State} {failure : Failure}
    (result : structBody input = .reject failure rejected) :
    DeclarativeGrammar.StructBodyRejects input.declarativeRemainder
      rejected.declarativeRemainder := by
  unfold structBody at result
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => simp [openingResult] at result
  | reject openingFailure openingRejected =>
      have rejectedEq := symbol_reject_state_eq .leftBrace .topItem openingResult
      subst openingRejected
      simp only [openingResult] at result
      cases result
      exact .openingMissing
        (symbol_reject_tokenKindAbsentAt .leftBrace .topItem openingResult)
  | ok opening afterOpening =>
      simp only [openingResult] at result
      exact .tailRejected opening.span
        (symbol_success_exactTokenParses .leftBrace .topItem openingResult)
        (structFields_reject_ordinaryOutcome_sound opening
          (afterOpening.remainingCount + 1) [] afterOpening failure rejected result)

private theorem closeStructBody_success_ordinary_sound (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) {input output : State} {body : StructBody}
    (result : closeStructBody opening fieldsRev input = .ok body output) :
    ∃ closingSpan,
      body = {
        span := SourceSpan.cover opening.span closingSpan
        fields := fieldsRev.reverse
      } ∧
      DeclarativeGrammar.ExactTokenParses (.symbol .rightBrace)
        input.declarativeRemainder closingSpan output.declarativeRemainder := by
  unfold closeStructBody at result
  rcases structBind_ok_components result with
    ⟨closing, afterClosing, closingResult, finished⟩
  cases finished
  exact ⟨closing.span, rfl,
    symbol_success_exactTokenParses .rightBrace .topItem closingResult⟩

private theorem structFields_success_ordinary_sound_strong (opening : Token) :
    ∀ fuel fieldsRev input body output,
      structFields opening fuel fieldsRev input = .ok body output →
      ∃ fields closingSpan,
        body = {
          span := SourceSpan.cover opening.span closingSpan
          fields := fieldsRev.reverse ++ fields
        } ∧
        DeclarativeGrammar.StructFieldTailOrdinaryParses
          input.declarativeRemainder fields closingSpan output.declarativeRemainder := by
  intro fuel
  induction fuel with
  | zero =>
      intro fieldsRev input body output result
      simp [structFields] at result
  | succ fuel inductionHypothesis =>
      intro fieldsRev input body output result
      unfold structFields at result
      cases closingPresent : isSymbol input .rightBrace with
      | true =>
          simp only [closingPresent, ite_true] at result
          rcases closeStructBody_success_ordinary_sound opening fieldsRev result with
            ⟨closingSpan, bodyEq, closingParsed⟩
          exact ⟨[], closingSpan, by simpa using bodyEq, .close closingSpan closingParsed⟩
      | false =>
          simp only [closingPresent, Bool.false_eq_true, ite_false] at result
          cases fieldResult : structField input with
          | invariant error => simp [fieldResult] at result
          | reject failure rejected => simp [fieldResult] at result
          | ok field afterField =>
              simp only [fieldResult] at result
              by_cases progress : afterField.cursor > input.cursor
              · simp only [progress, ite_true] at result
                rcases inductionHypothesis (field :: fieldsRev) afterField body output
                    result with ⟨fields, closingSpan, bodyEq, tailParsed⟩
                refine ⟨field :: fields, closingSpan, ?_,
                  .next (symbolAbsentAt_of_isSymbol_eq_false .rightBrace closingPresent)
                    (structField_success_ordinaryOutcome_sound fieldResult) progress
                    tailParsed⟩
                simpa [List.reverse_cons, List.append_assoc] using bodyEq
              · simp [progress] at result

/-- Every executable struct-body success records the exact brace span, the forward ordinary
fields and the final remainder. -/
theorem structBody_success_ordinaryOutcome_sound
    {input output : State} {body : StructBody}
    (result : structBody input = .ok body output) :
    DeclarativeGrammar.StructBodyOrdinaryOutcomeParses
      input.declarativeRemainder (body.span, body.fields) output.declarativeRemainder := by
  unfold structBody at result
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => simp [openingResult] at result
  | reject failure rejected => simp [openingResult] at result
  | ok opening afterOpening =>
      simp only [openingResult] at result
      rcases structFields_success_ordinary_sound_strong opening
          (afterOpening.remainingCount + 1) [] afterOpening body output result
        with ⟨fields, closingSpan, bodyEq, fieldsParsed⟩
      rw [bodyEq]
      exact .parsed opening.span closingSpan
        (symbol_success_exactTokenParses .leftBrace .topItem openingResult)
        fieldsParsed

/-- Package executable struct-body success and exact rejection. -/
theorem structBody_ordinaryOutcome_sound :
    (∀ {input output : State} {body : StructBody},
      structBody input = .ok body output →
        DeclarativeGrammar.StructBodyOrdinaryOutcomeParses
          input.declarativeRemainder (body.span, body.fields) output.declarativeRemainder) ∧
    (∀ {input rejected : State} {failure : Failure},
      structBody input = .reject failure rejected →
        DeclarativeGrammar.StructBodyRejects input.declarativeRemainder
          rejected.declarativeRemainder) :=
  ⟨structBody_success_ordinaryOutcome_sound, structBody_reject_ordinaryOutcome_sound⟩

/-- Re-export deterministic and exclusive struct-body outcomes. -/
theorem structBody_ordinaryOutcomeSpec :
    DeclarativeGrammar.DeterministicOutcomeSpec
      DeclarativeGrammar.StructBodyOrdinaryOutcomeParses
      DeclarativeGrammar.StructBodyRejects :=
  DeclarativeGrammar.structBodyDeterministicOutcomeSpec

/-- Re-export exact struct-body outcomes. -/
theorem structBody_exactOutcomeSpec :
    DeclarativeGrammar.ExactDeterministicOutcomeSpec
      DeclarativeGrammar.StructBodyOrdinaryOutcomeParses
      DeclarativeGrammar.StructBodyRejects :=
  DeclarativeGrammar.structBodyExactOutcomeSpec

/-- Two successful struct bodies have the same span, fields and declarative remainder. -/
theorem structBody_success_result_unique
    {input leftOutput rightOutput : State} {left right : StructBody}
    (leftResult : structBody input = .ok left leftOutput)
    (rightResult : structBody input = .ok right rightOutput) :
    left = right ∧
      leftOutput.declarativeRemainder = rightOutput.declarativeRemainder := by
  rcases structBody_exactOutcomeSpec.successResultUnique
      (structBody_success_ordinaryOutcome_sound leftResult)
      (structBody_success_ordinaryOutcome_sound rightResult) with
    ⟨bodyEq, outputEq⟩
  constructor
  · cases left
    cases right
    cases bodyEq
    rfl
  · exact outputEq

/-- Two struct-body rejections have the same declarative endpoint. -/
theorem structBody_reject_output_unique
    {input leftOutput rightOutput : State}
    {leftFailure rightFailure : Failure}
    (leftResult : structBody input = .reject leftFailure leftOutput)
    (rightResult : structBody input = .reject rightFailure rightOutput) :
    leftOutput.declarativeRemainder = rightOutput.declarativeRemainder :=
  DeclarativeGrammar.StructBodyRejects.output_unique
    (structBody_reject_ordinaryOutcome_sound leftResult)
    (structBody_reject_ordinaryOutcome_sound rightResult)

end StructInternals

/-! ## Ordinary outcomes of the declaration -/

/-- Every rejected struct declaration records the first rejecting stage among its marker, name,
optional generic parameters and body. -/
theorem structDecl_reject_ordinaryOutcome_sound
    (deriveAttribute : Option DeriveAttribute)
    {input rejected : State} {failure : Failure}
    (result : structDecl deriveAttribute input = .reject failure rejected) :
    DeclarativeGrammar.StructDeclRejects input.declarativeRemainder
      rejected.declarativeRemainder := by
  unfold structDecl at result
  cases markerResult : contextual .struct .topItem input with
  | invariant error => simp [bind, markerResult] at result
  | reject markerFailure markerRejected =>
      have markerRejectedEq := struct_contextual_reject_state_eq .struct .topItem
        markerResult
      subst markerRejected
      simp only [bind, markerResult] at result
      cases result
      exact .markerMissing
        (struct_contextual_reject_tokenKindAbsentAt .struct .topItem markerResult)
  | ok marker afterMarker =>
      simp only [bind, markerResult] at result
      have markerParsed := contextual_success_exactTokenParses .struct .topItem
        markerResult
      cases nameResult : identifier .topItem afterMarker with
      | invariant error => simp [nameResult] at result
      | reject nameFailure nameRejected =>
          simp only [nameResult] at result
          cases result
          exact .nameRejected marker.span markerParsed
            (identifier_reject_sound .topItem nameResult)
      | ok name afterName =>
          simp only [nameResult] at result
          have nameParsed := identifier_success_sound .topItem nameResult
          cases parametersResult : optionalGenericParameters afterName with
          | invariant error => simp [parametersResult] at result
          | reject parametersFailure parametersRejected =>
              simp only [parametersResult] at result
              cases result
              exact .parametersRejected marker.span markerParsed nameParsed
                (optionalGenericParameters_reject_sound parametersResult)
          | ok parameters afterParameters =>
              simp only [parametersResult] at result
              have parametersParsed :=
                optionalGenericParameters_ordinaryOutcome_sound.1 parametersResult
              cases bodyResult : StructInternals.structBody afterParameters with
              | invariant error => simp [bodyResult] at result
              | reject bodyFailure bodyRejected =>
                  simp only [bodyResult] at result
                  cases result
                  exact .bodyRejected marker.span markerParsed nameParsed parametersParsed
                    (StructInternals.structBody_reject_ordinaryOutcome_sound bodyResult)
              | ok body output => simp [bodyResult, pure] at result

/-- Every successful struct declaration follows the ordinary grammar for the supplied,
non-consuming derive attribute. -/
theorem structDecl_success_ordinaryOutcome_sound
    (deriveAttribute : Option DeriveAttribute)
    {input output : State} {declaration : EnumDecl}
    (result : structDecl deriveAttribute input = .ok declaration output) :
    DeclarativeGrammar.StructDeclOrdinaryParses deriveAttribute
      input.declarativeRemainder declaration output.declarativeRemainder := by
  unfold structDecl at result
  rcases structBind_ok_components result with ⟨marker, afterMarker, markerResult, rest⟩
  rcases structBind_ok_components rest with ⟨name, afterName, nameResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨parameters, afterParameters, parametersResult, rest⟩
  rcases structBind_ok_components rest with ⟨body, afterBody, bodyResult, finished⟩
  cases finished
  exact .parsed marker.span
    (contextual_success_exactTokenParses .struct .topItem markerResult)
    (identifier_success_sound .topItem nameResult)
    (optionalGenericParameters_ordinaryOutcome_sound.1 parametersResult)
    (StructInternals.structBody_success_ordinaryOutcome_sound bodyResult)

/-- Package struct-declaration success and exact four-stage rejection. -/
theorem structDecl_ordinaryOutcome_sound
    (deriveAttribute : Option DeriveAttribute) :
    (∀ {input output : State} {declaration : EnumDecl},
      structDecl deriveAttribute input = .ok declaration output →
        DeclarativeGrammar.StructDeclOrdinaryParses deriveAttribute
          input.declarativeRemainder declaration output.declarativeRemainder) ∧
    (∀ {input rejected : State} {failure : Failure},
      structDecl deriveAttribute input = .reject failure rejected →
        DeclarativeGrammar.StructDeclRejects input.declarativeRemainder
          rejected.declarativeRemainder) :=
  ⟨structDecl_success_ordinaryOutcome_sound deriveAttribute,
    structDecl_reject_ordinaryOutcome_sound deriveAttribute⟩

/-- Re-export deterministic and exclusive outcomes for one supplied derive attribute. -/
theorem structDecl_ordinaryOutcomeSpec
    (deriveAttribute : Option DeriveAttribute) :
    DeclarativeGrammar.DeterministicOutcomeSpec
      (DeclarativeGrammar.StructDeclOrdinaryParses deriveAttribute)
      DeclarativeGrammar.StructDeclRejects :=
  DeclarativeGrammar.structDeclDeterministicOutcomeSpec deriveAttribute

/-- Re-export exact struct-declaration outcomes at any fixed derive attribute. -/
theorem structDecl_exactOutcomeSpec
    (deriveAttribute : Option DeriveAttribute) :
    DeclarativeGrammar.ExactDeterministicOutcomeSpec
      (DeclarativeGrammar.StructDeclOrdinaryParses deriveAttribute)
      DeclarativeGrammar.StructDeclRejects :=
  DeclarativeGrammar.structDeclExactOutcomeSpec deriveAttribute

/-- At any fixed derive attribute, successful struct declarations fix their AST and declarative
remainder. -/
theorem structDecl_success_result_unique
    (deriveAttribute : Option DeriveAttribute)
    {input leftOutput rightOutput : State} {left right : EnumDecl}
    (leftResult : structDecl deriveAttribute input = .ok left leftOutput)
    (rightResult : structDecl deriveAttribute input = .ok right rightOutput) :
    left = right ∧
      leftOutput.declarativeRemainder = rightOutput.declarativeRemainder :=
  DeclarativeGrammar.StructDeclOrdinaryParses.result_unique deriveAttribute
    (structDecl_success_ordinaryOutcome_sound deriveAttribute leftResult)
    (structDecl_success_ordinaryOutcome_sound deriveAttribute rightResult)

/-- At any fixed derive attribute, struct-declaration rejections have one declarative
endpoint. -/
theorem structDecl_reject_output_unique
    (deriveAttribute : Option DeriveAttribute)
    {input leftOutput rightOutput : State}
    {leftFailure rightFailure : Failure}
    (leftResult : structDecl deriveAttribute input = .reject leftFailure leftOutput)
    (rightResult : structDecl deriveAttribute input = .reject rightFailure rightOutput) :
    leftOutput.declarativeRemainder = rightOutput.declarativeRemainder :=
  DeclarativeGrammar.StructDeclRejects.output_unique
    (structDecl_reject_ordinaryOutcome_sound deriveAttribute leftResult)
    (structDecl_reject_ordinaryOutcome_sound deriveAttribute rightResult)

/-! ## Token windows, cursors and source validity -/

namespace StructInternals

/-- A struct field's name and type belong to one source. -/
def FieldValidFor (file : SourceFile) (field : Identifier × TypeExpr) : Prop :=
  field.1.span.ValidFor file ∧ TypeExpr.ValidFor file field.2

namespace StructBody

/-- Every struct-body range and retained field belongs to one source. -/
def ValidFor (file : SourceFile) (body : StructBody) : Prop :=
  body.span.ValidFor file ∧ ∀ field ∈ body.fields, FieldValidFor file field

end StructBody

/-- Struct fields preserve every ordinary token window. -/
theorem structField_preservesTokenWindow : Parser.PreservesTokenWindow structField := by
  unfold structField
  apply Parser.bind_preservesTokenWindow (identifier_preservesTokenWindow .topItem)
  intro name
  apply Parser.bind_preservesTokenWindow (symbol_preservesTokenWindow .colon .topItem)
  intro colon
  apply Parser.bind_preservesTokenWindow typeExpr_preservesTokenWindow
  intro type
  apply Parser.bind_preservesTokenWindow (symbol_preservesTokenWindow .semicolon .topItem)
  intro semicolon
  exact Parser.pure_preservesTokenWindow _

/-- Successful struct fields never rewind the parser cursor. -/
theorem structField_cursorMonotoneOnSuccess : Parser.CursorMonotoneOnSuccess structField := by
  unfold structField
  apply Parser.bind_cursorMonotoneOnSuccess (identifier_cursorMonotoneOnSuccess .topItem)
  intro name
  apply Parser.bind_cursorMonotoneOnSuccess (symbol_cursorMonotoneOnSuccess .colon .topItem)
  intro colon
  apply Parser.bind_cursorMonotoneOnSuccess typeExpr_cursorMonotoneOnSuccess
  intro type
  apply Parser.bind_cursorMonotoneOnSuccess
    (symbol_cursorMonotoneOnSuccess .semicolon .topItem)
  intro semicolon
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- A successful struct field consumes its colon. -/
theorem structField_cursor_lt_onSuccess {input final : State} {field : Identifier × TypeExpr}
    (parsed : structField input = .ok field final) : input.cursor < final.cursor := by
  have stages := parsed
  unfold structField at stages
  rcases structBind_ok_components stages with ⟨name, afterName, nameResult, rest⟩
  rcases structBind_ok_components rest with ⟨colon, afterColon, colonResult, rest⟩
  rcases structBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨semicolon, afterSemicolon, semicolonResult, finished⟩
  cases finished
  exact Nat.lt_of_le_of_lt
    (identifier_cursorMonotoneOnSuccess .topItem input name afterName nameResult)
    (Nat.lt_of_lt_of_le
      (acceptToken_cursor_lt_onSuccess (.symbol .colon) .topItem (· == .symbol .colon)
        colonResult)
      (Nat.le_trans (typeExpr_cursorMonotoneOnSuccess afterColon type afterType typeResult)
        (symbol_cursorMonotoneOnSuccess .semicolon .topItem afterType semicolon _
          semicolonResult)))

/-- A struct field retains only ranges from its source. -/
theorem structField_validFor : structField.ValidFor FieldValidFor := by
  intro input inputValid
  have weak : structField.ValidFor (fun _ _ => True) := by
    unfold structField
    apply Parser.bind_validFor (identifier_validFor .topItem)
    intro name
    apply Parser.bind_validFor (symbol_validFor .colon .topItem)
    intro colon
    apply Parser.bind_validFor typeExpr_validFor
    intro type
    apply Parser.bind_validFor (symbol_validFor .semicolon .topItem)
    intro semicolon
    exact Parser.pure_validFor _ _ (fun _ => trivial)
  have weakResult := weak input inputValid
  cases parsed : structField input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [parsed] at weakResult
      exact weakResult
  | ok field final =>
      rw [parsed] at weakResult
      have stages := parsed
      unfold structField at stages
      rcases structBind_ok_components stages with ⟨name, afterName, nameResult, rest⟩
      rcases structBind_ok_components rest with ⟨colon, afterColon, colonResult, rest⟩
      rcases structBind_ok_components rest with ⟨type, afterType, typeResult, rest⟩
      rcases structBind_ok_components rest with
        ⟨semicolon, afterSemicolon, semicolonResult, finished⟩
      have nameReply := identifier_validFor .topItem input inputValid
      rw [nameResult] at nameReply
      have colonReply := symbol_validFor .colon .topItem afterName nameReply.2.1
      rw [colonResult] at colonReply
      have typeReply := typeExpr_validFor afterColon colonReply.2.1
      rw [typeResult] at typeReply
      have nameValid : name.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using nameReply.1
      have typeValid : TypeExpr.ValidFor input.file type := by
        simpa [colonReply.2.2, nameReply.2.2] using typeReply.1
      cases finished
      exact ⟨⟨nameValid, typeValid⟩, weakResult.2.1, weakResult.2.2⟩

/-- Closing a struct body retains its braces and accumulated fields. -/
private theorem closeStructBody_validFor (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) (input : State) (openingIndex : Nat)
    (inputValid : input.ValidFor)
    (openingFound : input.tokens[openingIndex]? = some opening)
    (openingBefore : openingIndex < input.cursor)
    (fieldsValid : ∀ field ∈ fieldsRev, FieldValidFor input.file field) :
    (closeStructBody opening fieldsRev input).ValidFor input StructBody.ValidFor := by
  unfold closeStructBody
  have closingReply := symbol_validFor .rightBrace .topItem input inputValid
  cases closingResult : symbol .rightBrace .topItem input with
  | invariant error =>
      simp only [bind, closingResult]
      trivial
  | reject failure rejected =>
      rw [closingResult] at closingReply
      simp only [bind, closingResult]
      exact closingReply
  | ok closing next =>
      rw [closingResult] at closingReply
      simp only [bind, closingResult, pure, Reply.ValidFor]
      have closingShape := symbol_ok_state_shape .rightBrace .topItem closingResult
      have closingAt := State.getElem?_eq_some_of_peek?_eq_some closingShape.1
      have openingValid :=
        inputValid.token_span_validFor_of_getElem?_eq_some openingFound
      have closingValid : closing.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using closingReply.1
      have separated := inputValid.token_end_le_token_start_of_getElem?_lt
        openingFound closingAt openingBefore
      have ordered : opening.span.startByte ≤ closing.span.endByte :=
        Nat.le_trans openingValid.2.1 (Nat.le_trans separated closingValid.2.1)
      refine ⟨⟨SourceSpan.cover_validFor openingValid closingValid ordered, ?_⟩,
        closingReply.2.1, closingReply.2.2⟩
      intro field member
      exact fieldsValid field (by simpa using member)

private theorem structFields_preservesTokensOnSuccess :
    Parser.PreservesTokensOnSuccess structField :=
  structField_preservesTokenWindow.preservesTokensOnSuccess

/-- The fuel-bounded field loop retains every parsed field and the body range. -/
theorem structFields_validFor (opening : Token) :
    ∀ fuel fieldsRev input openingIndex,
      input.ValidFor →
      input.tokens[openingIndex]? = some opening →
      openingIndex < input.cursor →
      (∀ field ∈ fieldsRev, FieldValidFor input.file field) →
      (structFields opening fuel fieldsRev input).ValidFor input StructBody.ValidFor := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel inductionHypothesis =>
      intro fieldsRev input openingIndex inputValid openingFound openingBefore fieldsValid
      unfold structFields
      split
      · exact closeStructBody_validFor opening fieldsRev input openingIndex
          inputValid openingFound openingBefore fieldsValid
      · have fieldReply := structField_validFor input inputValid
        cases fieldResult : structField input with
        | invariant error => trivial
        | reject failure rejected =>
            rw [fieldResult] at fieldReply
            exact fieldReply
        | ok field next =>
            rw [fieldResult] at fieldReply
            simp only
            split
            · have openingFoundNext : next.tokens[openingIndex]? = some opening := by
                simpa [structFields_preservesTokensOnSuccess input field next fieldResult]
                  using openingFound
              have accumulated : ∀ retained ∈ field :: fieldsRev,
                  FieldValidFor next.file retained := by
                intro retained member
                simp only [List.mem_cons] at member
                rcases member with retainedEq | retainedMember
                · subst retained
                  simpa [fieldReply.2.2] using fieldReply.1
                · simpa [fieldReply.2.2] using fieldsValid retained retainedMember
              have progress : input.cursor < next.cursor := by omega
              exact (inductionHypothesis (field :: fieldsRev) next openingIndex
                fieldReply.2.1 openingFoundNext (Nat.lt_trans openingBefore progress)
                  accumulated).of_file_eq fieldReply.2.2
            · trivial

/-- A complete struct body retains both braces and every field. -/
theorem structBody_validFor : structBody.ValidFor StructBody.ValidFor := by
  intro input inputValid
  unfold structBody
  have openingReply := symbol_validFor .leftBrace .topItem input inputValid
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [openingResult] at openingReply
      exact openingReply
  | ok opening next =>
      rw [openingResult] at openingReply
      have openingShape := symbol_ok_state_shape .leftBrace .topItem openingResult
      have openingAtInput := State.getElem?_eq_some_of_peek?_eq_some openingShape.1
      have openingAtNext : next.tokens[input.cursor]? = some opening := by
        simpa [openingShape.2] using openingAtInput
      exact (structFields_validFor opening (next.remainingCount + 1) [] next
        input.cursor openingReply.2.1 openingAtNext (by simp [openingShape.2])
          (by simp)).of_file_eq openingReply.2.2

/-- The field loop retains the opening brace as the body's left edge. -/
private theorem structFields_preservesOpeningStartOnSuccess (opening : Token) :
    ∀ fuel fieldsRev input body final,
      structFields opening fuel fieldsRev input = .ok body final →
        body.span.startByte = opening.span.startByte := by
  intro fuel
  induction fuel with
  | zero => intros; contradiction
  | succ fuel inductionHypothesis =>
      intro fieldsRev input body final parsed
      unfold structFields at parsed
      split at parsed
      · unfold closeStructBody at parsed
        rcases structBind_ok_components parsed with
          ⟨closing, afterClosing, closingResult, finished⟩
        cases finished
        rfl
      · cases fieldResult : structField input with
        | invariant error => simp [fieldResult] at parsed
        | reject failure rejected => simp [fieldResult] at parsed
        | ok field next =>
            simp only [fieldResult] at parsed
            split at parsed
            · exact inductionHypothesis (field :: fieldsRev) next body final parsed
            · contradiction

/-- A complete struct body starts at its opening brace token. -/
theorem structBody_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess structBody (·.span) := by
  intro input body final parsed
  unfold structBody at parsed
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening next =>
      simp only [openingResult] at parsed
      have openingShape := symbol_ok_state_shape .leftBrace .topItem openingResult
      have retained := structFields_preservesOpeningStartOnSuccess opening
        (next.remainingCount + 1) [] next body final parsed
      exact ⟨opening, openingShape.1, retained.symm⟩

private theorem closeStructBody_preservesTokenWindow (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) :
    Parser.PreservesTokenWindow (closeStructBody opening fieldsRev) := by
  unfold closeStructBody
  apply Parser.bind_preservesTokenWindow (symbol_preservesTokenWindow .rightBrace .topItem)
  intro closing
  exact Parser.pure_preservesTokenWindow _

/-- The fuel-bounded field loop preserves ordinary token windows. -/
theorem structFields_preservesTokenWindow (opening : Token) :
    ∀ fuel fieldsRev,
      Parser.PreservesTokenWindow (structFields opening fuel fieldsRev) := by
  intro fuel
  induction fuel with
  | zero => intro fieldsRev input; trivial
  | succ fuel inductionHypothesis =>
      intro fieldsRev input
      unfold structFields
      split
      · exact closeStructBody_preservesTokenWindow opening fieldsRev input
      · have fieldShape := structField_preservesTokenWindow input
        cases fieldResult : structField input with
        | ok field next =>
            rw [fieldResult] at fieldShape
            change (if next.cursor > input.cursor then
              structFields opening fuel (field :: fieldsRev) next
              else .invariant (.noProgress .topLevel next.currentSpan)
              ).PreservesTokenWindow input
            split
            · exact (inductionHypothesis (field :: fieldsRev) next).trans fieldShape
            · trivial
        | reject failure rejected =>
            rw [fieldResult] at fieldShape
            exact fieldShape
        | invariant error => trivial

/-- Struct bodies preserve every ordinary token window. -/
theorem structBody_preservesTokenWindow : Parser.PreservesTokenWindow structBody := by
  intro input
  unfold structBody
  have openingShape := symbol_preservesTokenWindow .leftBrace .topItem input
  cases openingResult : symbol .leftBrace .topItem input with
  | ok opening next =>
      rw [openingResult] at openingShape
      exact (structFields_preservesTokenWindow opening (next.remainingCount + 1) [] next).trans
        openingShape
  | reject failure rejected =>
      rw [openingResult] at openingShape
      exact openingShape
  | invariant error => trivial

theorem structBody_preservesTokensOnSuccess : Parser.PreservesTokensOnSuccess structBody :=
  structBody_preservesTokenWindow.preservesTokensOnSuccess

private theorem closeStructBody_cursorMonotoneOnSuccess (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) :
    Parser.CursorMonotoneOnSuccess (closeStructBody opening fieldsRev) := by
  unfold closeStructBody
  apply Parser.bind_cursorMonotoneOnSuccess
    (symbol_cursorMonotoneOnSuccess .rightBrace .topItem)
  intro closing
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- The fuel-bounded field loop never rewinds on success. -/
theorem structFields_cursorMonotoneOnSuccess (opening : Token) :
    ∀ fuel fieldsRev,
      Parser.CursorMonotoneOnSuccess (structFields opening fuel fieldsRev) := by
  intro fuel
  induction fuel with
  | zero =>
      intro fieldsRev input body next result
      unfold structFields at result
      contradiction
  | succ fuel inductionHypothesis =>
      intro fieldsRev input body next result
      unfold structFields at result
      split at result
      · exact closeStructBody_cursorMonotoneOnSuccess opening fieldsRev
          input body next result
      · cases fieldResult : structField input with
        | ok field afterField =>
            simp only [fieldResult] at result
            split at result
            · exact Nat.le_trans (Nat.le_of_lt (by assumption))
                (inductionHypothesis (field :: fieldsRev) afterField body next result)
            · contradiction
        | reject failure rejected => simp [fieldResult] at result
        | invariant error => simp [fieldResult] at result

/-- Successful struct-body parsing never rewinds its caller. -/
theorem structBody_cursorMonotoneOnSuccess : Parser.CursorMonotoneOnSuccess structBody := by
  intro input body final result
  unfold structBody at result
  cases openingResult : symbol .leftBrace .topItem input with
  | ok opening next =>
      simp only [openingResult] at result
      exact Nat.le_trans
        (symbol_cursorMonotoneOnSuccess .leftBrace .topItem input opening next openingResult)
        (structFields_cursorMonotoneOnSuccess opening (next.remainingCount + 1) [] next body
          final result)
  | reject failure rejected => simp [openingResult] at result
  | invariant error => simp [openingResult] at result

/-- A successful struct body consumes its opening brace. -/
theorem structBody_cursor_lt_onSuccess {input final : State} {body : StructBody}
    (parsed : structBody input = .ok body final) : input.cursor < final.cursor := by
  unfold structBody at parsed
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => simp [openingResult] at parsed
  | reject failure rejected => simp [openingResult] at parsed
  | ok opening next =>
      simp only [openingResult] at parsed
      exact Nat.lt_of_lt_of_le
        (acceptToken_cursor_lt_onSuccess (.symbol .leftBrace) .topItem
          (· == .symbol .leftBrace) openingResult)
        (structFields_cursorMonotoneOnSuccess opening (next.remainingCount + 1) [] next body
          final parsed)

end StructInternals

/-- The enum declaration a struct stands for is source-valid when its parts are. -/
private theorem structDeclOf_validFor {file : SourceFile}
    {deriveAttribute : Option DeriveAttribute} {markerSpan : SourceSpan} {name : Identifier}
    {parameters : Option GenericParameters} {bodySpan : SourceSpan}
    {fields : List (Identifier × TypeExpr)}
    (outerValid : (SourceSpan.cover
      (deriveAttribute.map (fun derive => derive.span) |>.getD markerSpan) bodySpan).ValidFor
        file)
    (derivesValid : ∀ retained ∈ deriveAttribute, DeriveAttribute.ValidFor file retained)
    (nameValid : name.span.ValidFor file)
    (parametersSpanValid : ∀ values ∈ parameters, values.span.ValidFor file)
    (parametersValid : ∀ values ∈ parameters, ∀ parameter ∈ values.elements.toList,
      parameter.span.ValidFor file)
    (bodyValid : bodySpan.ValidFor file)
    (constructorValid : (SourceSpan.cover name.span bodySpan).ValidFor file)
    (fieldsValid : ∀ field ∈ fields, StructInternals.FieldValidFor file field) :
    EnumDecl.ValidFor file
      (structDeclOf deriveAttribute markerSpan name parameters bodySpan fields) := by
  refine ⟨outerValid, derivesValid, nameValid, parametersSpanValid, parametersValid, bodyValid,
    ?_⟩
  intro constructor member
  simp only [structDeclOf, List.mem_singleton] at member
  subst member
  refine ⟨constructorValid, by simp, nameValid, ?_, ?_, ?_⟩
  · intro values member
    simp only [Option.mem_def, Option.some.injEq] at member
    subst member
    exact bodyValid
  · intro values member type typeMember
    simp only [Option.mem_def, Option.some.injEq] at member
    subst member
    simp only [List.mem_map] at typeMember
    rcases typeMember with ⟨field, fieldMember, rfl⟩
    exact (fieldsValid field fieldMember).2
  · intro names member fieldName nameMember
    simp only [Option.mem_def, Option.some.injEq] at member
    subst member
    simp only [List.mem_map] at nameMember
    rcases nameMember with ⟨field, fieldMember, rfl⟩
    exact (fieldsValid field fieldMember).1

/--
Complete struct declarations preserve all retained syntax. A supplied derive attribute must
already belong to the input and start no later than the current `struct` token.
-/
theorem structDecl_validFor (deriveAttribute : Option DeriveAttribute)
    {input : State} (inputValid : input.ValidFor)
    (deriveValid : Option.ValidFor DeriveAttribute.ValidFor input.file deriveAttribute)
    (deriveStartsBeforeCurrent : ∀ derive ∈ deriveAttribute,
      derive.span.startByte ≤ input.currentSpan.startByte) :
    (structDecl deriveAttribute input).ValidFor input EnumDecl.ValidFor := by
  have weak : (structDecl deriveAttribute).ValidFor (fun _ _ => True) := by
    unfold structDecl
    apply Parser.bind_validFor (contextual_validFor .struct .topItem)
    intro marker
    apply Parser.bind_validFor (identifier_validFor .topItem)
    intro name
    apply Parser.bind_validFor optionalGenericParameters_validFor
    intro parameters
    apply Parser.bind_validFor StructInternals.structBody_validFor
    intro body
    exact Parser.pure_validFor _ (fun _ _ => True) (fun _ => trivial)
  have weakResult := weak input inputValid
  cases parsed : structDecl deriveAttribute input with
  | invariant error => trivial
  | reject failure rejected =>
      rw [parsed] at weakResult
      exact weakResult
  | ok declaration final =>
      rw [parsed] at weakResult
      have stages := parsed
      unfold structDecl at stages
      rcases structBind_ok_components stages with ⟨marker, afterMarker, markerResult, rest⟩
      rcases structBind_ok_components rest with ⟨name, afterName, nameResult, rest⟩
      rcases structBind_ok_components rest with
        ⟨parameters, afterParameters, parametersResult, rest⟩
      rcases structBind_ok_components rest with ⟨body, afterBody, bodyResult, finished⟩
      have markerValid := contextual_validFor .struct .topItem input inputValid
      rw [markerResult] at markerValid
      have nameValid := identifier_validFor .topItem afterMarker markerValid.2.1
      rw [nameResult] at nameValid
      have parametersValid := optionalGenericParameters_validFor afterName nameValid.2.1
      rw [parametersResult] at parametersValid
      have bodyValid := StructInternals.structBody_validFor afterParameters
        parametersValid.2.1
      rw [bodyResult] at bodyValid
      have markerSpanValid : marker.span.ValidFor input.file := by
        simpa only [Located.ValidFor] using markerValid.1
      have nameSpanValid : name.span.ValidFor input.file := by
        simpa only [Located.ValidFor, markerValid.2.2] using nameValid.1
      have parametersValidInput : Option.ValidFor
          (NonemptyDelimitedList.ValidFor Located.ValidFor) input.file parameters := by
        simpa [nameValid.2.2, markerValid.2.2] using parametersValid.1
      have bodyValidInput : StructInternals.StructBody.ValidFor input.file body := by
        simpa [parametersValid.2.2, nameValid.2.2, markerValid.2.2] using bodyValid.1
      have markerShape := acceptToken_ok_state_shape (.contextual .struct)
        .topItem (·.isContextual .struct) markerResult
      have markerAt := State.getElem?_eq_some_of_peek?_eq_some markerShape.1
      have markerTokens := contextual_preservesTokensOnSuccess .struct .topItem input marker
        afterMarker markerResult
      rcases identifier_ok_state_shape .topItem nameResult with
        ⟨nameToken, nameFound, nameSpan, nameTokens, nameCursor⟩
      have nameAt : input.tokens[afterMarker.cursor]? = some nameToken := by
        simpa [markerTokens] using State.getElem?_eq_some_of_peek?_eq_some nameFound
      rcases StructInternals.structBody_startsAtCurrentTokenOnSuccess
          afterParameters body afterBody bodyResult with ⟨opening, openingFound, bodyStart⟩
      have openingAt : input.tokens[afterParameters.cursor]? = some opening := by
        have found := State.getElem?_eq_some_of_peek?_eq_some openingFound
        simpa [optionalGenericParameters_preservesTokensOnSuccess afterName
            parameters afterParameters parametersResult, nameTokens, markerTokens] using found
      have parametersMonotone := optionalGenericParameters_cursorMonotoneOnSuccess afterName
        parameters afterParameters parametersResult
      have markerProgress := acceptToken_cursor_lt_onSuccess (.contextual .struct) .topItem
        (·.isContextual .struct) markerResult
      have nameBeforeOpening : afterMarker.cursor < afterParameters.cursor := by omega
      have cursorOrder : input.cursor < afterParameters.cursor := by omega
      have nameBeforeBody : name.span.endByte ≤ body.span.startByte := by
        rw [← bodyStart, ← nameSpan]
        exact inputValid.token_end_le_token_start_of_getElem?_lt nameAt openingAt
          nameBeforeOpening
      have markerBeforeBody : marker.span.startByte ≤ body.span.endByte := by
        have separated := inputValid.token_end_le_token_start_of_getElem?_lt
          markerAt openingAt cursorOrder
        exact Nat.le_trans markerSpanValid.2.1 (Nat.le_trans separated (by
          rw [bodyStart]
          exact bodyValidInput.1.2.1))
      let startSpan := deriveAttribute.map (fun derive => derive.span)
        |>.getD marker.span
      have startValid : startSpan.ValidFor input.file := by
        cases deriveAttribute with
        | none => simpa [startSpan] using markerSpanValid
        | some derive =>
            simpa [startSpan, Option.ValidFor] using deriveValid.1
      have startBeforeBody : startSpan.startByte ≤ body.span.endByte := by
        cases deriveAttribute with
        | none => simpa [startSpan] using markerBeforeBody
        | some derive =>
            have before := deriveStartsBeforeCurrent derive (by simp)
            have currentIsMarker : input.currentSpan = marker.span := by
              simp [State.currentSpan, markerShape.1]
            rw [currentIsMarker] at before
            exact Nat.le_trans before markerBeforeBody
      have outerValid := SourceSpan.cover_validFor startValid bodyValidInput.1
        startBeforeBody
      have retainedDerivesValid : ∀ retained ∈ deriveAttribute,
          DeriveAttribute.ValidFor input.file retained := by
        intro retained member
        cases deriveAttribute with
        | none => simp at member
        | some derive =>
            have retainedEq : retained = derive := by simpa using member.symm
            subst retained
            simpa only [Option.ValidFor] using deriveValid
      have parametersSpanValid : ∀ values ∈ parameters, values.span.ValidFor input.file := by
        intro values member
        rw [Option.mem_def] at member
        subst member
        simpa [Option.ValidFor] using parametersValidInput.1
      have parametersElementsValid : ∀ values ∈ parameters,
          ∀ parameter ∈ values.elements.toList, parameter.span.ValidFor input.file := by
        intro values member parameter parameterMember
        rw [Option.mem_def] at member
        subst member
        exact parametersValidInput.2 parameter parameterMember
      have constructorValid := SourceSpan.cover_validFor nameSpanValid bodyValidInput.1
        (Nat.le_trans nameSpanValid.2.1 (Nat.le_trans nameBeforeBody bodyValidInput.1.2.1))
      cases finished
      exact ⟨structDeclOf_validFor outerValid retainedDerivesValid nameSpanValid
        parametersSpanValid parametersElementsValid bodyValidInput.1 constructorValid
        bodyValidInput.2, weakResult.2.1, weakResult.2.2⟩

/-- The no-derive struct parser has an unconditional declaration contract. -/
theorem structDecl_none_validFor : (structDecl none).ValidFor EnumDecl.ValidFor := by
  intro input inputValid
  exact structDecl_validFor none inputValid (by trivial) (by simp)

/-- Complete struct declarations preserve every ordinary token window. -/
theorem structDecl_preservesTokenWindow (deriveAttribute : Option DeriveAttribute) :
    Parser.PreservesTokenWindow (structDecl deriveAttribute) := by
  unfold structDecl
  apply Parser.bind_preservesTokenWindow (contextual_preservesTokenWindow .struct .topItem)
  intro marker
  apply Parser.bind_preservesTokenWindow (identifier_preservesTokenWindow .topItem)
  intro name
  apply Parser.bind_preservesTokenWindow optionalGenericParameters_preservesTokenWindow
  intro parameters
  apply Parser.bind_preservesTokenWindow StructInternals.structBody_preservesTokenWindow
  intro body
  exact Parser.pure_preservesTokenWindow _

theorem structDecl_preservesTokensOnSuccess (deriveAttribute : Option DeriveAttribute) :
    Parser.PreservesTokensOnSuccess (structDecl deriveAttribute) :=
  (structDecl_preservesTokenWindow deriveAttribute).preservesTokensOnSuccess

/-- Complete struct declarations never rewind the parser cursor. -/
theorem structDecl_cursorMonotoneOnSuccess (deriveAttribute : Option DeriveAttribute) :
    Parser.CursorMonotoneOnSuccess (structDecl deriveAttribute) := by
  unfold structDecl
  apply Parser.bind_cursorMonotoneOnSuccess
    (contextual_cursorMonotoneOnSuccess .struct .topItem)
  intro marker
  apply Parser.bind_cursorMonotoneOnSuccess (identifier_cursorMonotoneOnSuccess .topItem)
  intro name
  apply Parser.bind_cursorMonotoneOnSuccess optionalGenericParameters_cursorMonotoneOnSuccess
  intro parameters
  apply Parser.bind_cursorMonotoneOnSuccess
    StructInternals.structBody_cursorMonotoneOnSuccess
  intro body
  exact Parser.pure_cursorMonotoneOnSuccess _

/-- Without a derive attribute, a struct starts at its current `struct` token. -/
theorem structDecl_none_startsAtCurrentTokenOnSuccess :
    Parser.StartsAtCurrentTokenOnSuccess (structDecl none) (·.span) := by
  unfold structDecl
  apply Parser.bind_startsAtCurrentTokenOnSuccess_of_first
    (contextual_startsAtCurrentTokenOnSuccess .struct .topItem)
  intro marker input declaration final parsed
  rcases structBind_ok_components parsed with ⟨name, afterName, _nameResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨parameters, afterParameters, _parametersResult, rest⟩
  rcases structBind_ok_components rest with ⟨body, afterBody, _bodyResult, finished⟩
  cases finished
  rfl

/-- With a derive attribute, the declaration retains its supplied start. -/
theorem structDecl_some_preservesDerivedStartOnSuccess
    (deriveAttribute : DeriveAttribute) {input final : State} {declaration : EnumDecl}
    (parsed : structDecl (some deriveAttribute) input = .ok declaration final) :
    deriveAttribute.span.startByte = declaration.span.startByte := by
  unfold structDecl at parsed
  rcases structBind_ok_components parsed with ⟨marker, afterMarker, _markerResult, rest⟩
  rcases structBind_ok_components rest with ⟨name, afterName, _nameResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨parameters, afterParameters, _parametersResult, rest⟩
  rcases structBind_ok_components rest with ⟨body, afterBody, _bodyResult, finished⟩
  cases finished
  rfl

/-- Every complete struct consumes its contextual marker. -/
theorem structDecl_cursor_lt_onSuccess (deriveAttribute : Option DeriveAttribute)
    {input final : State} {declaration : EnumDecl}
    (parsed : structDecl deriveAttribute input = .ok declaration final) :
    input.cursor < final.cursor := by
  unfold structDecl at parsed
  rcases structBind_ok_components parsed with ⟨marker, afterMarker, markerResult, rest⟩
  rcases structBind_ok_components rest with ⟨name, afterName, nameResult, rest⟩
  rcases structBind_ok_components rest with
    ⟨parameters, afterParameters, parametersResult, rest⟩
  rcases structBind_ok_components rest with ⟨body, afterBody, bodyResult, finished⟩
  cases finished
  exact Nat.lt_of_lt_of_le
    (acceptToken_cursor_lt_onSuccess (.contextual .struct) .topItem (·.isContextual .struct)
      markerResult)
    (Nat.le_trans
      (identifier_cursorMonotoneOnSuccess .topItem afterMarker name afterName nameResult)
      (Nat.le_trans (optionalGenericParameters_cursorMonotoneOnSuccess afterName parameters
        afterParameters parametersResult)
        (StructInternals.structBody_cursorMonotoneOnSuccess afterParameters body _
          bodyResult)))

/-! ## Totality -/

namespace StructInternals

/-- A struct field has only ordinary outcomes on valid input. -/
theorem structField_invariantFreeOnValid : Parser.InvariantFreeOnValid structField := by
  unfold structField
  apply Parser.bind_invariantFreeOnValid (identifier_validFor .topItem)
    (identifier_ordinary .topItem).invariantFreeOnValid
  intro name
  apply Parser.bind_invariantFreeOnValid (symbol_validFor .colon .topItem)
    (symbol_ordinary .colon .topItem).invariantFreeOnValid
  intro colon
  apply Parser.bind_invariantFreeOnValid typeExpr_validFor typeExpr_invariantFreeOnValid
  intro type
  apply Parser.bind_invariantFreeOnValid (symbol_validFor .semicolon .topItem)
    (symbol_ordinary .semicolon .topItem).invariantFreeOnValid
  intro semicolon
  exact Parser.pure_invariantFreeOnValid (name, type)

theorem structField_ordinary (input : State) (inputValid : input.ValidFor) :
    (∃ field next, structField input = .ok field next) ∨
      (∃ failure next, structField input = .reject failure next) :=
  structField_invariantFreeOnValid input inputValid

theorem structField_ne_invariant (input : State) (inputValid : input.ValidFor)
    (error : ParserInvariantError) : structField input ≠ .invariant error :=
  structField_invariantFreeOnValid.ne_invariant input inputValid error

/-- A struct field is a strict reusable parser element. -/
theorem structField_elementTotalityContract : ElementTotalityContract structField := {
  validFor := structField_validFor.mono (fun _ _ _ => trivial)
  preservesTokenWindow := structField_preservesTokenWindow
  cursorLtOnSuccess := structField_cursor_lt_onSuccess
  invariantFree := structField_ne_invariant
}

private theorem closeStructBody_ordinary (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) :
    Parser.Ordinary (closeStructBody opening fieldsRev) := by
  intro input
  rcases (symbol_ordinary .rightBrace .topItem) input with
    ⟨closing, next, closingResult⟩ | ⟨failure, rejected, closingResult⟩
  · exact Or.inl ⟨{
      span := SourceSpan.cover opening.span closing.span
      fields := fieldsRev.reverse
    }, next, by simp only [closeStructBody, bind, closingResult, pure]⟩
  · exact Or.inr ⟨failure, rejected, by simp only [closeStructBody, bind, closingResult]⟩

/--
Strict field progress spends one unit of the loop's explicit fuel bound. Thus neither fuel
exhaustion nor the no-progress invariant is reachable.
-/
theorem structFields_ordinary_of_remainingCount_lt (opening : Token) :
    ∀ fuel fieldsRev input,
      input.ValidFor → input.remainingCount < fuel →
      (∃ body next, structFields opening fuel fieldsRev input = .ok body next) ∨
      (∃ failure next, structFields opening fuel fieldsRev input = .reject failure next) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel inductionHypothesis =>
      intro fieldsRev input inputValid adequate
      unfold structFields
      by_cases closes : isSymbol input .rightBrace
      · simpa only [closes, ite_true] using closeStructBody_ordinary opening fieldsRev input
      · rcases structField_ordinary input inputValid with
          ⟨field, next, fieldResult⟩ | ⟨failure, rejected, fieldResult⟩
        · have fieldReply := structField_validFor input inputValid
          rw [fieldResult] at fieldReply
          have fieldWindow := structField_preservesTokenWindow input
          rw [fieldResult] at fieldWindow
          have progress := structField_cursor_lt_onSuccess fieldResult
          have nextAdequate : next.remainingCount < fuel :=
            remainingCount_lt_after_strict_progress fieldReply.2.1 fieldWindow.2 progress
              adequate
          simpa only [closes, Bool.false_eq_true, ite_false, fieldResult, ite_eq_left progress] using
            inductionHypothesis (field :: fieldsRev) next fieldReply.2.1 nextAdequate
        · exact Or.inr ⟨failure, rejected, by
            simp only [closes, Bool.false_eq_true, ite_false, fieldResult]⟩

/-- Production fuel is exactly one more than the remaining token count. -/
theorem structFields_production_ordinary (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) (input : State) (inputValid : input.ValidFor) :
    (∃ body next,
      structFields opening (input.remainingCount + 1) fieldsRev input = .ok body next) ∨
      (∃ failure next,
        structFields opening (input.remainingCount + 1) fieldsRev input =
          .reject failure next) :=
  structFields_ordinary_of_remainingCount_lt opening (input.remainingCount + 1) fieldsRev input
    inputValid (by omega)

/-- A struct body has only ordinary outcomes on valid input. -/
theorem structBody_invariantFreeOnValid : Parser.InvariantFreeOnValid structBody := by
  intro input inputValid
  rcases (symbol_ordinary .leftBrace .topItem) input with
    ⟨opening, next, openingResult⟩ | ⟨failure, rejected, openingResult⟩
  · have openingReply := symbol_validFor .leftBrace .topItem input inputValid
    rw [openingResult] at openingReply
    simpa only [structBody, openingResult] using
      structFields_production_ordinary opening [] next openingReply.2.1
  · exact Or.inr ⟨failure, rejected, by simp only [structBody, openingResult]⟩

theorem structBody_ordinary (input : State) (inputValid : input.ValidFor) :
    (∃ body next, structBody input = .ok body next) ∨
      (∃ failure next, structBody input = .reject failure next) :=
  structBody_invariantFreeOnValid input inputValid

theorem structBody_ne_invariant (input : State) (inputValid : input.ValidFor)
    (error : ParserInvariantError) : structBody input ≠ .invariant error :=
  structBody_invariantFreeOnValid.ne_invariant input inputValid error

end StructInternals

/-- Every production stage of a struct declaration has an ordinary outcome. -/
theorem structDecl_invariantFreeOnValid (deriveAttribute : Option DeriveAttribute) :
    Parser.InvariantFreeOnValid (structDecl deriveAttribute) := by
  unfold structDecl
  apply Parser.bind_invariantFreeOnValid (contextual_validFor .struct .topItem)
    (contextual_ordinary .struct .topItem).invariantFreeOnValid
  intro marker
  apply Parser.bind_invariantFreeOnValid (identifier_validFor .topItem)
    (identifier_ordinary .topItem).invariantFreeOnValid
  intro name
  apply Parser.bind_invariantFreeOnValid optionalGenericParameters_validFor
    optionalGenericParameters_invariantFreeOnValid
  intro parameters
  apply Parser.bind_invariantFreeOnValid StructInternals.structBody_validFor
    StructInternals.structBody_invariantFreeOnValid
  intro body
  exact Parser.pure_invariantFreeOnValid
    (structDeclOf deriveAttribute marker.span name parameters body.span body.fields)

theorem structDecl_ordinary (deriveAttribute : Option DeriveAttribute)
    (input : State) (inputValid : input.ValidFor) :
    (∃ declaration next, structDecl deriveAttribute input = .ok declaration next) ∨
      (∃ failure next, structDecl deriveAttribute input = .reject failure next) :=
  structDecl_invariantFreeOnValid deriveAttribute input inputValid

theorem structDecl_ne_invariant (deriveAttribute : Option DeriveAttribute)
    (input : State) (inputValid : input.ValidFor) (error : ParserInvariantError) :
    structDecl deriveAttribute input ≠ .invariant error :=
  (structDecl_invariantFreeOnValid deriveAttribute).ne_invariant input inputValid error

/-! ## Diagnostic reflection and the exact grammar -/

namespace StructInternals

/-- Struct-field parsing cannot erase an incoming diagnostic. -/
theorem structField_reflectsDiagnosticFreeOnSuccess :
    Parser.ReflectsDiagnosticFreeOnSuccess structField := by
  unfold structField
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (identifier_reflectsDiagnosticFreeOnSuccess .topItem)
  intro name
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (symbol_reflectsDiagnosticFreeOnSuccess .colon .topItem)
  intro colon
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess typeExpr_reflectsDiagnosticFreeOnSuccess
  intro type
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (symbol_reflectsDiagnosticFreeOnSuccess .semicolon .topItem)
  intro semicolon
  exact Parser.pure_reflectsDiagnosticFreeOnSuccess _

private theorem closeStructBody_reflectsDiagnosticFreeOnSuccess (opening : Token)
    (fieldsRev : List (Identifier × TypeExpr)) :
    Parser.ReflectsDiagnosticFreeOnSuccess (closeStructBody opening fieldsRev) := by
  unfold closeStructBody
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (symbol_reflectsDiagnosticFreeOnSuccess .rightBrace .topItem)
  intro closing
  exact Parser.pure_reflectsDiagnosticFreeOnSuccess _

private theorem structFields_reflectsDiagnosticFreeOnSuccess (opening : Token) :
    ∀ fuel fieldsRev,
      Parser.ReflectsDiagnosticFreeOnSuccess (structFields opening fuel fieldsRev) := by
  intro fuel
  induction fuel with
  | zero =>
      intro fieldsRev input body next result diagnosticFree
      simp [structFields] at result
  | succ fuel inductionHypothesis =>
      intro fieldsRev input body next result diagnosticFree
      unfold structFields at result
      split at result
      · exact closeStructBody_reflectsDiagnosticFreeOnSuccess opening fieldsRev input body
          next result diagnosticFree
      · cases fieldResult : structField input with
        | invariant error => simp [fieldResult] at result
        | reject failure rejected => simp [fieldResult] at result
        | ok field afterField =>
            simp only [fieldResult] at result
            split at result
            · exact structField_reflectsDiagnosticFreeOnSuccess input field afterField
                fieldResult (inductionHypothesis (field :: fieldsRev) afterField body next
                  result diagnosticFree)
            · contradiction

/-- Struct-body parsing cannot erase an incoming diagnostic. -/
theorem structBody_reflectsDiagnosticFreeOnSuccess :
    Parser.ReflectsDiagnosticFreeOnSuccess structBody := by
  intro input body next result diagnosticFree
  unfold structBody at result
  cases openingResult : symbol .leftBrace .topItem input with
  | invariant error => simp [openingResult] at result
  | reject failure rejected => simp [openingResult] at result
  | ok opening afterOpening =>
      simp only [openingResult] at result
      exact symbol_reflectsDiagnosticFreeOnSuccess .leftBrace .topItem input opening
        afterOpening openingResult
        (structFields_reflectsDiagnosticFreeOnSuccess opening (afterOpening.remainingCount + 1)
          [] afterOpening body next result diagnosticFree)

/-- Every successful struct field follows its exact grammar. -/
theorem structField_success_sound {input next : State} {field : Identifier × TypeExpr}
    (result : structField input = .ok field next) :
    DeclarativeGrammar.StructFieldParses input.declarativeRemainder field
      next.declarativeRemainder :=
  structField_success_ordinaryOutcome_sound result

private theorem structFieldTail_exact_of_ordinary
    {input output : DeclarativeGrammar.Remainder} {fields : List (Identifier × TypeExpr)}
    {closingSpan : SourceSpan}
    (parsed : DeclarativeGrammar.StructFieldTailOrdinaryParses input fields closingSpan
      output) :
    DeclarativeGrammar.StructFieldTailParses input fields closingSpan output := by
  induction parsed with
  | close closingSpan closingParsed => exact .close closingSpan closingParsed
  | next closingAbsent fieldParsed _ _ inductionHypothesis =>
      exact .next closingAbsent fieldParsed inductionHypothesis

private theorem structBody_exact_of_ordinary
    {input output : DeclarativeGrammar.Remainder} {bodySpan : SourceSpan}
    {fields : List (Identifier × TypeExpr)}
    (parsed : DeclarativeGrammar.StructBodyOrdinaryParses input bodySpan fields output) :
    DeclarativeGrammar.StructBodyParses input bodySpan fields output := by
  cases parsed with
  | parsed openingSpan closingSpan openingParsed fieldsParsed =>
      exact .parsed openingSpan closingSpan openingParsed
        (structFieldTail_exact_of_ordinary fieldsParsed)

/-- Every successful struct body follows its exact forward field grammar. -/
theorem structBody_success_sound {input next : State} {body : StructBody}
    (result : structBody input = .ok body next) :
    DeclarativeGrammar.StructBodyParses input.declarativeRemainder body.span body.fields
      next.declarativeRemainder :=
  structBody_exact_of_ordinary (structBody_success_ordinaryOutcome_sound result)

/-- Struct-body grammar soundness composes with retained-source validity. -/
theorem structBody_success_sound_and_validFor {input next : State} {body : StructBody}
    (inputValid : input.ValidFor) (result : structBody input = .ok body next) :
    DeclarativeGrammar.StructBodyParses input.declarativeRemainder body.span body.fields
        next.declarativeRemainder ∧
      StructBody.ValidFor input.file body := by
  refine ⟨structBody_success_sound result, ?_⟩
  have valid := structBody_validFor input inputValid
  rw [result] at valid
  exact valid.1

end StructInternals

/-- Struct declaration parsing cannot erase an incoming diagnostic. -/
theorem structDecl_reflectsDiagnosticFreeOnSuccess (deriveAttribute : Option DeriveAttribute) :
    Parser.ReflectsDiagnosticFreeOnSuccess (structDecl deriveAttribute) := by
  unfold structDecl
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (contextual_reflectsDiagnosticFreeOnSuccess .struct .topItem)
  intro marker
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    (identifier_reflectsDiagnosticFreeOnSuccess .topItem)
  intro name
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    optionalGenericParameters_reflectsDiagnosticFreeOnSuccess
  intro parameters
  apply Parser.bind_reflectsDiagnosticFreeOnSuccess
    StructInternals.structBody_reflectsDiagnosticFreeOnSuccess
  intro body
  exact Parser.pure_reflectsDiagnosticFreeOnSuccess _

private theorem structDecl_exact_of_ordinary (deriveAttribute : Option DeriveAttribute)
    {input output : DeclarativeGrammar.Remainder} {declaration : EnumDecl}
    (parsed : DeclarativeGrammar.StructDeclOrdinaryParses deriveAttribute input declaration
      output) :
    DeclarativeGrammar.StructDeclParses deriveAttribute input declaration output := by
  cases parsed with
  | parsed markerSpan markerParsed nameParsed parametersParsed bodyParsed =>
      exact .parsed markerSpan markerParsed nameParsed parametersParsed
        (StructInternals.structBody_exact_of_ordinary bodyParsed)

/-- Every successful struct declaration follows its exact retained grammar. -/
theorem structDecl_success_sound (deriveAttribute : Option DeriveAttribute)
    {input next : State} {declaration : EnumDecl}
    (result : structDecl deriveAttribute input = .ok declaration next) :
    DeclarativeGrammar.StructDeclParses deriveAttribute
      input.declarativeRemainder declaration next.declarativeRemainder :=
  structDecl_exact_of_ordinary deriveAttribute
    (structDecl_success_ordinaryOutcome_sound deriveAttribute result)

/-- Struct grammar soundness composes with the supplied derive contract. -/
theorem structDecl_success_sound_and_validFor
    (deriveAttribute : Option DeriveAttribute)
    {input next : State} {declaration : EnumDecl}
    (inputValid : input.ValidFor)
    (deriveValid : Option.ValidFor DeriveAttribute.ValidFor input.file deriveAttribute)
    (deriveStartsBeforeCurrent : ∀ derive ∈ deriveAttribute,
      derive.span.startByte ≤ input.currentSpan.startByte)
    (result : structDecl deriveAttribute input = .ok declaration next) :
    DeclarativeGrammar.StructDeclParses deriveAttribute
        input.declarativeRemainder declaration next.declarativeRemainder ∧
      EnumDecl.ValidFor input.file declaration := by
  refine ⟨structDecl_success_sound deriveAttribute result, ?_⟩
  have valid := structDecl_validFor deriveAttribute inputValid deriveValid
    deriveStartsBeforeCurrent
  rw [result] at valid
  exact valid.1

/-- The no-derive struct parser has unconditional grammar and validity soundness. -/
theorem structDecl_none_success_sound_and_validFor
    {input next : State} {declaration : EnumDecl}
    (inputValid : input.ValidFor)
    (result : structDecl none input = .ok declaration next) :
    DeclarativeGrammar.StructDeclParses none input.declarativeRemainder
        declaration next.declarativeRemainder ∧
      EnumDecl.ValidFor input.file declaration :=
  structDecl_success_sound_and_validFor none inputValid (by trivial) (by simp) result

end Solcore.Syntax.Parser
