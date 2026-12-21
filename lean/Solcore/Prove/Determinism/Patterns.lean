import Solcore.SourceSemantics.Dynamic.Preservation
import Solcore.SourceSemantics.Dynamic.Fault

/-! Ordered pattern matching fixes the consumed prefix, bindings and selected arm. -/
namespace Solcore.SourceSemantics.Dynamic

mutual
  theorem PatternInstructionMatches.functional (first : PatternInstructionMatches c v code bs rest) :
      ∀ {bs' rest'}, PatternInstructionMatches c v code bs' rest' → bs = bs' ∧ rest = rest' :=
    match first with
    | .wildcard | .binder | .integerLiteral _ | .boolLiteral => by
      intro second; cases second; exact ⟨rfl, rfl⟩
    | .constructor _ _ children => by
      intro second
      cases second with | constructor _ _ others => exact PatternInstructionsMatch.functional children others
    | .tuple packed arity children => by
      intro second
      cases second with
      | tuple packed' arity' others =>
        cases packed.injective_of_length_eq packed' (arity.trans arity'.symm)
        exact PatternInstructionsMatch.functional children others
    | .uint256Word child => by
      intro second
      cases second with | uint256Word other => exact PatternInstructionsMatch.functional child other
  termination_by structural first

  theorem PatternInstructionsMatch.functional (first : PatternInstructionsMatch c vs code bs rest) :
      ∀ {bs' rest'}, PatternInstructionsMatch c vs code bs' rest' → bs = bs' ∧ rest = rest' :=
    match first with
    | .nil => by intro second; cases second; exact ⟨rfl, rfl⟩
    | .cons head tail => by
      intro second
      cases second with
      | cons head' tail' =>
        obtain ⟨rfl, rfl⟩ := PatternInstructionMatches.functional head head'
        obtain ⟨rfl, rfl⟩ := PatternInstructionsMatch.functional tail tail'
        exact ⟨rfl, rfl⟩
  termination_by structural first
end

mutual
  theorem PatternInstructionMatches.consumes (h : PatternInstructionMatches c v code bs rest) :
      PatternInstructionSkips code rest :=
    match h with
    | .wildcard => .wildcard
    | .binder => .binder
    | .integerLiteral _ => .integerLiteral
    | .boolLiteral => .boolLiteral
    | .constructor _ arity children => .constructor (arity ▸ PatternInstructionsMatch.consumes children)
    | .tuple _ arity children => .tuple (arity ▸ PatternInstructionsMatch.consumes children)
    | .uint256Word child => .uint256Word (PatternInstructionsMatch.consumes child)
  termination_by structural h

  theorem PatternInstructionsMatch.consumes (h : PatternInstructionsMatch c vs code bs rest) :
      PatternInstructionsSkip code vs.length rest :=
    match h with
    | .nil => .zero
    | .cons head tail => .succ (PatternInstructionMatches.consumes head) (PatternInstructionsMatch.consumes tail)
  termination_by structural h
end

theorem PatternMatches.functional (first : PatternMatches c p v bs) (second : PatternMatches c p v bs') :
    bs = bs' := by
  cases first with
  | intro rep matched =>
    cases second with
    | intro rep' matched' =>
      cases MatchPatternSourceRepresents.rootArity_unique rep rep'
      exact (PatternInstructionMatches.functional matched matched').1

theorem PatternMatches.excludes_nonmatch (h : PatternMatches c p v bs) (miss : PatternDoesNotMatch c p v) :
    False := by
  cases h with
  | intro rep matched =>
    cases miss with
    | intro rep' mismatch =>
      cases MatchPatternSourceRepresents.rootArity_unique rep rep'
      exact mismatch.excludes matched

private theorem excludes_malformed_of_delimited {p : Frontend.SourceInference.TypedMatchPattern}
    (rep : MatchPatternSourceRepresents c p.source p.resolution n)
    (consumes : PatternInstructionSkips (matchPatternResolutionInstructions p.resolution n) []) :
    ¬ PatternMalformed c p := by
  intro malformed
  cases malformed with
  | source missing => exact missing _ rep
  | «prefix» other broken => cases MatchPatternSourceRepresents.rootArity_unique rep other; exact broken consumes

theorem PatternMatches.excludes_malformed (h : PatternMatches c p v bs) : ¬ PatternMalformed c p := by
  cases h with
  | intro rep matched => exact excludes_malformed_of_delimited rep (PatternInstructionMatches.consumes matched)

theorem PatternDoesNotMatch.excludes_malformed (miss : PatternDoesNotMatch c p v) : ¬ PatternMalformed c p := by
  cases miss with
  | intro rep mismatch => exact excludes_malformed_of_delimited rep mismatch.consumes

theorem MatchCasesSelect.functional (first : MatchCasesSelect c v arms fallback a)
    (second : MatchCasesSelect c v arms fallback b) : a = b := by
  induction first generalizing b with
  | head matched =>
    cases second with
    | head matched' => rw [matched.functional matched']
    | tail miss _ => exact (matched.excludes_nonmatch miss).elim
  | tail miss _ ih =>
    cases second with
    | head matched => exact (matched.excludes_nonmatch miss).elim
    | tail _ tail => exact ih tail
  | default | noBranch => cases second; rfl

theorem MatchCasesSelect.excludes_patternFault (selected : MatchCasesSelect c v arms fallback a)
    (fault : MatchCasesPatternFault c v arms) : False := by
  induction selected with
  | head matched =>
    cases fault with
    | head malformed => exact matched.excludes_malformed malformed
    | tail miss _ => exact matched.excludes_nonmatch miss
  | tail miss _ ih =>
    cases fault with
    | head malformed => exact miss.excludes_malformed malformed
    | tail _ later => exact ih later
  | default | noBranch => cases fault

end Solcore.SourceSemantics.Dynamic
