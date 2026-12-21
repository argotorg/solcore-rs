import Solcore.Syntax.Lexer.Properties
import Solcore.Syntax.Parser
import Solcore.Syntax.Parser.Internal.FileProofs
import Solcore.Syntax.Parser.Internal.TriviaProofs
import Solcore.Syntax.Parser.Internal.DeriveSoundness
import Solcore.Syntax.Parser.Internal.ContractProofs
import Solcore.Syntax.Parser.Internal.Basics
import Solcore.Syntax.Parser.Internal.ParameterSoundness
import Solcore.Syntax.Parser.State
import Solcore.Syntax.Parser.Internal.YulExpressionSoundness

/-!
Proofs about the parsers of the public entry points: token-window and cursor laws, source
validity, soundness against the declarative grammar, and exact outcomes.
-/

section
-- leanmerge: from Solcore.Syntax.Parser.Properties
/-! Source-provenance laws for the total canonical parser. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

/-- Every result produced by the public lexer passes parser preflight. -/
theorem lex_ok_validateLexed
    (file : SourceFile) (lexed : LexedFile)
    (result : Lexer.lex file = .ok lexed) :
    validateLexed file lexed = .ok () :=
  validateLexed_validFor_ok file lexed
    (Lexer.lex_ok_validFor file lexed result)

/-- Parser preflight cannot reject a result produced by the public lexer. -/
theorem lex_ok_validateLexed_error_impossible
    (file : SourceFile) (lexed : LexedFile)
    (lexing : Lexer.lex file = .ok lexed)
    (error : ParserInvariantError)
    (validation : validateLexed file lexed = .error error) : False := by
  rw [lex_ok_validateLexed file lexed lexing] at validation
  contradiction

/-- A successful token-to-file parse consumed a preflight-valid lexer result. -/
theorem parseLexed_ok_input_validFor
    (file : SourceFile) (lexed : LexedFile) (output : ParseOutput)
    (result : parseLexed file lexed = .ok output) :
    lexed.ValidFor file := by
  unfold parseLexed at result
  cases validation : validateLexed file lexed with
  | error error =>
      rw [validation] at result
      contradiction
  | ok witness =>
      cases witness
      exact validateLexed_ok_validFor file lexed validation

/-- A successful complete-file grammar result has canonical file provenance. -/
theorem sourceFile_ok_provenance
    (comments : List Comment) (state next : State) (parsed : ParsedFile)
    (result : sourceFile comments state = .ok parsed next) :
    parsed.source = state.file.id ∧
      parsed.span = SourceSpan.fullFile state.file := by
  simp only [sourceFile] at result
  split at result
  · rcases result with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · contradiction
  · contradiction

/-- A successful complete-file grammar result retains every lexical comment. -/
theorem sourceFile_ok_comments
    (comments : List Comment) (state next : State) (parsed : ParsedFile)
    (result : sourceFile comments state = .ok parsed next) :
    parsed.comments = comments := by
  simp only [sourceFile] at result
  split at result
  · rcases result with ⟨rfl, rfl⟩
    rfl
  · contradiction
  · contradiction

/-- `parseLexed` cannot change the source owner or complete-file span. -/
theorem parseLexed_ok_provenance
    (file : SourceFile) (lexed : LexedFile) (output : ParseOutput)
    (result : parseLexed file lexed = .ok output) :
    output.parsed.source = file.id ∧
      output.parsed.span = SourceSpan.fullFile file := by
  unfold parseLexed at result
  cases validation : validateLexed file lexed with
  | error error =>
      rw [validation] at result
      change Except.error error = Except.ok output at result
      contradiction
  | ok validationWitness =>
      rw [validation] at result
      change (match checkNesting lexed.tokens with
        | some diagnostic => Except.ok ({
            parsed := {
              source := file.id
              span := SourceSpan.fullFile file
              items := []
              comments := lexed.comments
            }
            tokens := lexed.tokens
            lexicalDiagnostics := lexed.diagnostics
            parseDiagnostics :=
              filterParseDiagnostics file lexed.diagnostics [diagnostic]
          } : ParseOutput)
        | none =>
            match sourceFile lexed.comments (State.initial file lexed) with
            | .ok parsed finalState => Except.ok ({
                parsed
                tokens := lexed.tokens
                lexicalDiagnostics := lexed.diagnostics
                parseDiagnostics := filterParseDiagnostics file
                  lexed.diagnostics finalState.diagnostics
              } : ParseOutput)
            | .reject failure _ =>
                Except.error (ParserInvariantError.noProgress
                  .topLevel failure.span)
            | .invariant error => Except.error error) =
              Except.ok output at result
      cases nesting : checkNesting lexed.tokens with
      | some diagnostic =>
          simp only [nesting] at result
          cases result
          exact ⟨rfl, rfl⟩
      | none =>
          simp only [nesting] at result
          cases grammar : sourceFile lexed.comments
              (State.initial file lexed) with
          | ok parsed finalState =>
              simp only [grammar] at result
              cases result
              exact sourceFile_ok_provenance lexed.comments
                (State.initial file lexed) finalState parsed grammar
          | reject failure failedState =>
              simp only [grammar] at result
              contradiction
          | invariant error =>
              simp only [grammar] at result
              contradiction

/--
`parseLexed` retains the validated lexer output used by downstream provenance
checks. The parser neither retokenizes nor rewrites lexical diagnostics or the
complete source-order comment stream.
-/
theorem parseLexed_ok_retention
    (file : SourceFile) (lexed : LexedFile) (output : ParseOutput)
    (result : parseLexed file lexed = .ok output) :
    output.tokens = lexed.tokens ∧
      output.lexicalDiagnostics = lexed.diagnostics ∧
      output.parsed.comments = lexed.comments := by
  unfold parseLexed at result
  cases validation : validateLexed file lexed with
  | error error =>
      rw [validation] at result
      change Except.error error = Except.ok output at result
      contradiction
  | ok validationWitness =>
      rw [validation] at result
      change (match checkNesting lexed.tokens with
        | some diagnostic => Except.ok ({
            parsed := {
              source := file.id
              span := SourceSpan.fullFile file
              items := []
              comments := lexed.comments
            }
            tokens := lexed.tokens
            lexicalDiagnostics := lexed.diagnostics
            parseDiagnostics :=
              filterParseDiagnostics file lexed.diagnostics [diagnostic]
          } : ParseOutput)
        | none =>
            match sourceFile lexed.comments (State.initial file lexed) with
            | .ok parsed finalState => Except.ok ({
                parsed
                tokens := lexed.tokens
                lexicalDiagnostics := lexed.diagnostics
                parseDiagnostics := filterParseDiagnostics file
                  lexed.diagnostics finalState.diagnostics
              } : ParseOutput)
            | .reject failure _ =>
                Except.error (ParserInvariantError.noProgress
                  .topLevel failure.span)
            | .invariant error => Except.error error) =
              Except.ok output at result
      cases nesting : checkNesting lexed.tokens with
      | some diagnostic =>
          simp only [nesting] at result
          cases result
          exact ⟨rfl, rfl, rfl⟩
      | none =>
          simp only [nesting] at result
          cases grammar : sourceFile lexed.comments
              (State.initial file lexed) with
          | ok parsed finalState =>
              simp only [grammar] at result
              cases result
              exact ⟨rfl, rfl, sourceFile_ok_comments lexed.comments
                (State.initial file lexed) finalState parsed grammar⟩
          | reject failure failedState =>
              simp only [grammar] at result
              contradiction
          | invariant error =>
              simp only [grammar] at result
              contradiction

/-- Successful public parsing retains exact input source and full-file span. -/
theorem parse_ok_provenance
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    output.parsed.source = file.id ∧
      output.parsed.span = SourceSpan.fullFile file := by
  unfold parse at result
  cases lexing : Lexer.lex file with
  | error diagnostic => simp [lexing] at result
  | ok lexed =>
      cases parsing : parseLexed file lexed with
      | error error => simp [lexing, parsing] at result
      | ok parsedOutput =>
          have definition : parsedOutput = output := by
            simpa [lexing, parsing] using result
          subst output
          exact parseLexed_ok_provenance file lexed parsedOutput parsing

/-- The public parser can never expose the lexer's reserved invariant error. -/
theorem parse_lexerInvariant_impossible
    (file : SourceFile) (diagnostic : LexicalDiagnostic)
    (result : parse file = .error (.lexerInvariant diagnostic)) : False := by
  rcases Lexer.lex_exists_ok file with ⟨lexed, lexing⟩
  unfold parse at result
  rw [lexing] at result
  cases parsing : parseLexed file lexed with
  | error parserError => simp [parsing] at result
  | ok output => simp [parsing] at result

/-- Every remaining public parser error comes from `parseLexed`. -/
theorem parse_error_parserInvariant
    (file : SourceFile) (error : SyntaxInvariantError)
    (result : parse file = .error error) :
    ∃ lexed parserError,
      Lexer.lex file = .ok lexed ∧
      parseLexed file lexed = .error parserError ∧
      error = .parserInvariant parserError := by
  rcases Lexer.lex_exists_ok file with ⟨lexed, lexing⟩
  unfold parse at result
  rw [lexing] at result
  cases parsing : parseLexed file lexed with
  | error parserError =>
      simp only [parsing] at result
      cases result
      exact ⟨lexed, parserError, lexing, parsing, rfl⟩
  | ok output => simp [parsing] at result

/--
Every public parser error occurs after both public lexing and parser preflight
have succeeded. This classifies the failing stage without assuming a global
constructor-provenance theorem for grammar invariants.
-/
theorem parse_error_after_preflight
    (file : SourceFile) (error : SyntaxInvariantError)
    (result : parse file = .error error) :
    ∃ lexed parserError,
      Lexer.lex file = .ok lexed ∧
      validateLexed file lexed = .ok () ∧
      parseLexed file lexed = .error parserError ∧
      error = .parserInvariant parserError := by
  rcases parse_error_parserInvariant file error result with
    ⟨lexed, parserError, lexing, parsing, definition⟩
  exact ⟨lexed, parserError, lexing,
    lex_ok_validateLexed file lexed lexing, parsing, definition⟩

/--
Every successful public parse exposes a successful lexer/parser composition and
the exact retained lexical carriers that produced its output.
-/
theorem parse_ok_lexed_provenance
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    ∃ lexed,
      Lexer.lex file = .ok lexed ∧
      parseLexed file lexed = .ok output ∧
      output.tokens = lexed.tokens ∧
      output.lexicalDiagnostics = lexed.diagnostics ∧
      output.parsed.comments = lexed.comments := by
  unfold parse at result
  cases lexing : Lexer.lex file with
  | error diagnostic => simp [lexing] at result
  | ok lexed =>
      cases parsing : parseLexed file lexed with
      | error error => simp [lexing, parsing] at result
      | ok parsedOutput =>
          have definition : parsedOutput = output := by
            simpa [lexing, parsing] using result
          subst output
          exact ⟨lexed, rfl, parsing,
            parseLexed_ok_retention file lexed parsedOutput parsing⟩

/--
A successful public parse exposes one preflight-valid lexer carrier together
with all exact carriers retained by the parser output.
-/
theorem parse_ok_valid_lexed_provenance
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    ∃ lexed,
      Lexer.lex file = .ok lexed ∧
      parseLexed file lexed = .ok output ∧
      lexed.ValidFor file ∧
      output.tokens = lexed.tokens ∧
      output.lexicalDiagnostics = lexed.diagnostics ∧
      output.parsed.comments = lexed.comments := by
  rcases parse_ok_lexed_provenance file output result with
    ⟨lexed, lexing, parsing, tokens, diagnostics, comments⟩
  exact ⟨lexed, lexing, parsing,
    parseLexed_ok_input_validFor file lexed output parsing,
    tokens, diagnostics, comments⟩

/-- Every retained lexical carrier of a successful parse has valid provenance. -/
theorem parse_ok_retained_spans_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    (∀ token ∈ output.tokens, token.span.ValidFor file) ∧
      (∀ comment ∈ output.parsed.comments, comment.span.ValidFor file) ∧
      (∀ diagnostic ∈ output.lexicalDiagnostics,
        diagnostic.span.ValidFor file) := by
  rcases parse_ok_valid_lexed_provenance file output result with
    ⟨lexed, _lexing, _parsing, valid, tokens, diagnostics, comments⟩
  refine ⟨?_, ?_, ?_⟩
  · intro token member
    exact valid.token_span (by simpa only [tokens] using member)
  · intro comment member
    exact valid.comment_span (by simpa only [comments] using member)
  · intro diagnostic member
    exact valid.diagnostic_span (by simpa only [diagnostics] using member)

/-- Every output token of a successful public parse has a valid source span. -/
theorem parse_ok_tokens_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    ∀ token ∈ output.tokens, token.span.ValidFor file :=
  (parse_ok_retained_spans_validFor file output result).1

/-- Every retained comment of a successful public parse has a valid span. -/
theorem parse_ok_comments_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    ∀ comment ∈ output.parsed.comments, comment.span.ValidFor file :=
  (parse_ok_retained_spans_validFor file output result).2.1

/-- Every lexical diagnostic of a successful public parse has a valid span. -/
theorem parse_ok_lexicalDiagnostics_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    ∀ diagnostic ∈ output.lexicalDiagnostics,
      diagnostic.span.ValidFor file :=
  (parse_ok_retained_spans_validFor file output result).2.2

/-- Public parser tokens retain the complete validated source-order contract. -/
theorem parse_ok_tokens_sequence_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    SpanSequence.ValidFor file (fun token : Token => token.span)
      0 output.tokens := by
  rcases parse_ok_valid_lexed_provenance file output result with
    ⟨lexed, _lexing, _parsing, valid, tokens, _diagnostics, _comments⟩
  simpa only [tokens] using valid.tokens

/-- Retained parser comments preserve their validated source-order contract. -/
theorem parse_ok_comments_sequence_validFor
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    SpanSequence.ValidFor file (fun comment : Comment => comment.span)
      0 output.parsed.comments := by
  rcases parse_ok_valid_lexed_provenance file output result with
    ⟨lexed, _lexing, _parsing, valid, _tokens, _diagnostics, comments⟩
  simpa only [comments] using valid.comments

/-- Public parser tokens are pairwise nonoverlapping in written order. -/
theorem parse_ok_tokens_pairwise_nonoverlap
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    output.tokens.Pairwise fun left right =>
      left.span.endByte ≤ right.span.startByte :=
  (parse_ok_tokens_sequence_validFor file output result).pairwise_nonoverlap

/-- Retained comments are pairwise nonoverlapping in written order. -/
theorem parse_ok_comments_pairwise_nonoverlap
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    output.parsed.comments.Pairwise fun left right =>
      left.span.endByte ≤ right.span.startByte :=
  (parse_ok_comments_sequence_validFor file output result).pairwise_nonoverlap

theorem parse_ok_source
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    output.parsed.source = file.id :=
  (parse_ok_provenance file output result).1

theorem parse_ok_span
    (file : SourceFile) (output : ParseOutput)
    (result : parse file = .ok output) :
    output.parsed.span = SourceSpan.fullFile file :=
  (parse_ok_provenance file output result).2

end Solcore.Syntax.Parser
end

section
-- leanmerge: from Solcore.Syntax.Parser.PragmaKeywordExecutionProperties
/-! Exact execution and top-level dispatch at an independently supplied pragma
keyword. No later declaration stage is assumed to succeed. -/

set_option autoImplicit false

namespace Solcore.Syntax.Parser

/-- The exact independent pragma token fixes the current executable lookahead. -/
theorem peekKind_eq_pragma_of_exactTokenParses
    {input : State} {marker : SourceSpan} {after : DeclarativeGrammar.Remainder}
    (parsed : DeclarativeGrammar.ExactTokenParses (.keyword .pragmaKw)
      input.declarativeRemainder marker after) :
    input.peekKind? = some (.keyword .pragmaKw) := by
  have current := parsed.1
  change input.cursor < input.window.endIndex ∧
    input.tokens[input.cursor]? = some { span := marker, value := .keyword .pragmaKw }
    at current
  unfold State.peekKind? State.peek?
  simp only [current.1, ↓reduceIte, current.2, Option.map_some]

/-- Consuming the independently supplied marker changes only the cursor. -/
theorem pragmaKeyword_eq_ok_of_exactTokenParses
    {input : State} {marker : SourceSpan} {after : DeclarativeGrammar.Remainder}
    (parsed : DeclarativeGrammar.ExactTokenParses (.keyword .pragmaKw)
      input.declarativeRemainder marker after) :
    keyword .pragmaKw .pragmaDecl input =
      .ok { span := marker, value := .keyword .pragmaKw }
        { input with cursor := input.cursor + 1 } := by
  have current := parsed.1
  change input.cursor < input.window.endIndex ∧
    input.tokens[input.cursor]? = some { span := marker, value := .keyword .pragmaKw }
    at current
  have found : input.peek? = some { span := marker, value := .keyword .pragmaKw } := by
    unfold State.peek?
    simp only [current.1, ↓reduceIte, current.2]
  have accepted : ((.keyword .pragmaKw : TokenKind) == .keyword .pragmaKw) = true := rfl
  simp only [keyword, acceptToken, found, accepted, ite_true]

namespace FileInternals

/-- A pragma marker is a recognized file-level stopping boundary. -/
theorem atTopItemStart_eq_true_of_pragmaToken
    {input : State} {marker : SourceSpan} {after : DeclarativeGrammar.Remainder}
    (parsed : DeclarativeGrammar.ExactTokenParses (.keyword .pragmaKw)
      input.declarativeRemainder marker after) :
    atTopItemStart input = true := by
  unfold atTopItemStart
  rw [peekKind_eq_pragma_of_exactTokenParses parsed]
  rfl

/-- A leading pragma marker bypasses the earlier import/export guards and
selects the pragma leaf without changing its input. -/
theorem plainTopItem_eq_pragma_of_exactTokenParses
    {input : State} {marker : SourceSpan} {after : DeclarativeGrammar.Remainder}
    (parsed : DeclarativeGrammar.ExactTokenParses (.keyword .pragmaKw)
      input.declarativeRemainder marker after) :
    plainTopItem input = mapTopItem pragmaDecl wrapPragma input := by
  have found := peekKind_eq_pragma_of_exactTokenParses parsed
  have importAbsent : isKeyword input .importKw = false := by
    unfold isKeyword; rw [found]; rfl
  have exportAbsent : isKeyword input .exportKw = false := by
    unfold isKeyword; rw [found]; rfl
  have pragmaPresent : isKeyword input .pragmaKw = true := by
    unfold isKeyword; rw [found]; rfl
  simp only [plainTopItem, importAbsent, exportAbsent, pragmaPresent,
    Bool.false_eq_true, ite_false, ite_true]

/-- The same marker is not a derive hash, so derive-aware dispatch is plain. -/
theorem topItem_eq_pragma_of_exactTokenParses
    {input : State} {marker : SourceSpan} {after : DeclarativeGrammar.Remainder}
    (parsed : DeclarativeGrammar.ExactTokenParses (.keyword .pragmaKw)
      input.declarativeRemainder marker after) :
    topItem input = mapTopItem pragmaDecl wrapPragma input := by
  have found := peekKind_eq_pragma_of_exactTokenParses parsed
  have noHash : isSymbol input .hash = false := by
    unfold isSymbol; rw [found]; rfl
  simp only [topItem, noHash, Bool.false_eq_true, ite_false]
  exact plainTopItem_eq_pragma_of_exactTokenParses parsed

end FileInternals
end Solcore.Syntax.Parser
end
