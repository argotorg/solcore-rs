import Solcore.Prove.Eval.Evidence
import Solcore.Prove.Eval.Primitive

/-!
# Patterns, matched

The selection of a `match` arm as a function. Main declarations: `matchValues` (a list of
values against the head of an instruction stream), `matchPattern?` (one arm's pattern) and
`selectCase?` (the first arm that matches), with `selectCase?_sound`: the selection satisfies
`MatchCasesSelect`.

An arm is passed over only with a derivation that its pattern has no match, so `matchValues`
gives three results: a match with its bindings, no match, or neither established. It is
recursive on a fuel that `matchPattern?` supplies, so that the kernel evaluates it. Covered
sources: wildcard, binder, `true` and `false`, integer literal at a builtin integer type,
constructor, tuple and group. `uint256(p)`, a leading-dot Boolean and a bare name that names a
constructor are not covered.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## Tuples, unpacked -/

/-- The values that a tuple of `count` elements packs into a value. -/
def unpackValues : Nat → Value → Option (List Value)
  | 0, .unit => some []
  | 0, _ => none
  | 1, value => some [value]
  | count + 2, .product first packed =>
      match unpackValues (count + 1) packed with
      | some rest => some (first :: rest)
      | none => none
  | _ + 2, _ => none

theorem unpackValues_sound :
    ∀ {count : Nat} {value : Value} {elements : List Value},
      unpackValues count value = some elements →
        ValuesPack elements value ∧ elements.length = count
  | 0, value, _, found => by
      cases value <;> simp only [unpackValues, reduceCtorEq, Option.some.injEq] at found
      cases found
      exact ⟨.nil, rfl⟩
  | 1, value, _, found => by
      cases found
      exact ⟨.singleton value, rfl⟩
  | count + 2, value, _, found => by
      cases value <;> simp only [unpackValues, reduceCtorEq] at found
      split at found
      · next rest tail =>
          cases found
          obtain ⟨packs, length⟩ := unpackValues_sound tail
          cases rest with
          | nil => cases length
          | cons second others => exact ⟨.cons packs, by simp [length]⟩
      · cases found

theorem unpackValues_complete {elements : List Value} {value : Value}
    (packs : ValuesPack elements value) : unpackValues elements.length value = some elements := by
  induction packs with
  | nil => rfl
  | singleton value => rfl
  | cons tail induction =>
      simp only [List.length_cons] at induction ⊢
      rw [unpackValues, induction]

/-! ## The source of a pattern -/

/-- Whether the catalog has a constructor of this name with the instantiation's identity. -/
def constructorSpelling (context : SourceSemantics.Context) (name : String)
    (instantiation : DataConstructorInstantiation) : Bool :=
  context.signatures.dataTypes.any fun signature =>
    signature.constructors.any fun candidate =>
      decide (candidate.id = instantiation.constructor) && decide (candidate.name = name)

theorem constructorSpelling_sound {context : SourceSemantics.Context} {name : String}
    {instantiation : DataConstructorInstantiation}
    (accepted : constructorSpelling context name instantiation = true) :
    ConstructorPatternSpellingValid context name instantiation := by
  unfold constructorSpelling at accepted
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨signature, signatureMember, candidate, candidateMember, identity, spelling⟩ := accepted
  exact ⟨signature, signatureMember, candidate, candidateMember, identity, spelling⟩

/-- The number of patterns under a pattern's root, where its source is one that its resolution
can have. -/
def rootArity? (context : SourceSemantics.Context) :
    MatchPatternSource → MatchPatternResolution → Option Nat
  | .group _ inner, resolution => rootArity? context inner resolution
  | .wildcard _ _, .wildcard => some 0
  | .integerLiteral _ literal, .integerLiteral source _ =>
      if literal.value = source then some 0 else none
  | .integerLiteral _ literal, .integerLiteralVia source _ _ =>
      if literal.value = source then some 0 else none
  | .binder _ name, .binder binder => if binder.name = name then some 0 else none
  | .binder _ name, .boolLiteral value =>
      if name = boolPatternSpelling value then some 0 else none
  | .constructor _ _ _ name argumentCount, .constructor instantiation _ =>
      if constructorSpelling context name instantiation = true then some argumentCount else none
  | .tuple _ elementCount, .tuple _ => some elementCount
  | _, _ => none

theorem rootArity?_sound {context : SourceSemantics.Context} :
    ∀ (source : MatchPatternSource) {resolution : MatchPatternResolution} {arity : Nat},
      rootArity? context source resolution = some arity →
        MatchPatternSourceRepresents context source resolution arity
  | .group _ inner, _, _, found => by
      rw [rootArity?] at found
      exact .group (rootArity?_sound inner found)
  | .wildcard _ _, resolution, _, found => by
      cases resolution <;> simp only [rootArity?, Option.some.injEq, reduceCtorEq] at found
      cases found
      exact .wildcard
  | .integerLiteral _ literal, resolution, _, found => by
      cases resolution <;> simp only [rootArity?, reduceCtorEq] at found
      · split at found
        · next same =>
            cases found
            exact .integerLiteral same
        · cases found
      · split at found
        · next same =>
            cases found
            exact .integerLiteralVia same
        · cases found
  | .binder _ name, resolution, _, found => by
      cases resolution <;> simp only [rootArity?, reduceCtorEq] at found
      · split at found
        · next same =>
            cases found
            exact .binder same
        · cases found
      · split at found
        · next same =>
            cases found
            exact .boolLiteral same
        · cases found
  | .constructor _ _ _ name argumentCount, resolution, _, found => by
      cases resolution <;> simp only [rootArity?, reduceCtorEq] at found
      split at found
      · next spelling =>
          cases found
          exact .constructor (constructorSpelling_sound spelling)
      · cases found
  | .tuple _ elementCount, resolution, _, found => by
      cases resolution <;> simp only [rootArity?, Option.some.injEq, reduceCtorEq] at found
      cases found
      exact .tuple

/-! ## Instruction streams -/

/-- The stream after `count` patterns. -/
def skipPatterns : Nat → Nat → List MatchPatternInstruction → Option (List MatchPatternInstruction)
  | 0, _, _ => none
  | _ + 1, 0, instructions => some instructions
  | fuel + 1, count + 1, instructions =>
      let afterHead :=
        match instructions with
        | [] => none
        | .wildcard :: rest => some rest
        | .integerLiteral _ _ :: rest => some rest
        | .binder _ :: rest => some rest
        | .boolLiteral _ :: rest => some rest
        | .constructor _ argumentCount :: rest => skipPatterns fuel argumentCount rest
        | .tuple elementCount :: rest => skipPatterns fuel elementCount rest
        | .uint256Word :: rest => skipPatterns fuel 1 rest
      match afterHead with
      | some afterHead => skipPatterns fuel count afterHead
      | none => none

theorem skipPatterns_sound :
    ∀ (fuel : Nat) {count : Nat} {instructions rest : List MatchPatternInstruction},
      skipPatterns fuel count instructions = some rest →
        PatternInstructionsSkip instructions count rest
  | 0, _, _, _, found => by cases found
  | _ + 1, 0, _, _, found => by
      cases found
      exact .zero
  | fuel + 1, count + 1, instructions, _, found => by
      simp only [skipPatterns] at found
      split at found
      · next afterHead head =>
          refine .succ ?_ (skipPatterns_sound fuel found)
          split at head
          · cases head
          · cases head
            exact .wildcard
          · cases head
            exact .integerLiteral
          · cases head
            exact .binder
          · cases head
            exact .boolLiteral
          · exact .constructor (skipPatterns_sound fuel head)
          · exact .tuple (skipPatterns_sound fuel head)
          · exact .uint256Word (skipPatterns_sound fuel head)
      · cases found

/-- What matching values against the head of an instruction stream gives. -/
inductive PatternResult where
  /-- The patterns match with these bindings, and the stream goes on at `rest`. -/
  | matched (bindings : List (TypedBinder × Value)) (rest : List MatchPatternInstruction)
  /-- The patterns have no match, and end before `rest`. -/
  | mismatch (rest : List MatchPatternInstruction)
  /-- Neither is established. -/
  | stuck

/-- Whether two constructor instantiations agree in what matching observes. -/
def instantiationsAgree (left right : DataConstructorInstantiation) : Bool :=
  decide (left.constructor = right.constructor) &&
    decide (left.payloadTypes = right.payloadTypes) &&
    decide (left.resultType = right.resultType)

theorem instantiationsAgree_iff {left right : DataConstructorInstantiation} :
    instantiationsAgree left right = true ↔ ConstructorInstantiationsAgree left right := by
  simp only [instantiationsAgree, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨identity, payloads⟩, result⟩
    exact ⟨identity, payloads, result⟩
  · rintro ⟨identity, payloads, result⟩
    exact ⟨⟨identity, payloads⟩, result⟩

theorem scalarEqual?_eq {left right : Value} (found : scalarEqual? left right = some true) :
    left = right :=
  (scalarEqual?_true found).1

theorem scalarEqual?_ne {left right : Value} (found : scalarEqual? left right = some false) :
    left ≠ right := by
  unfold scalarEqual? at found
  intro same
  split at found
  · cases found
  all_goals first
    | cases found
    | (simp only [Option.some.injEq, decide_eq_false_iff_not] at found
       cases same
       exact found rfl)

/-- One value against the pattern at the head of a stream, given the matching of a list of
values against a stream. A constructor pattern's and a tuple pattern's children are matched
by `matchList`. -/
def matchHead (context : SourceSemantics.Context)
    (matchList : List Value → List MatchPatternInstruction → PatternResult)
    (skip : Nat → List MatchPatternInstruction → Option (List MatchPatternInstruction))
    (value : Value) : List MatchPatternInstruction → PatternResult
  | [] => .stuck
  | .wildcard :: rest => .matched [] rest
  | .binder binder :: rest => .matched [(binder, value)] rest
  | .boolLiteral expected :: rest =>
      match value with
      | .bool actual => if actual = expected then .matched [] rest else .mismatch rest
      | _ => .stuck
  | .integerLiteral source resolution :: rest =>
      if requirementProves context resolution.requirement
          (ProgramSignatures.builtinIntPredicate resolution.targetType) = true then
        match integerLiteralValue? source resolution with
        | some expected =>
            match scalarEqual? value expected with
            | some true => .matched [] rest
            | some false => .mismatch rest
            | none => .stuck
        | none => .stuck
      else .stuck
  | .constructor expected argumentCount :: rest =>
      match value with
      | .constructed actual arguments =>
          if arguments.length = argumentCount ∧ instantiationsAgree actual expected = true then
            matchList arguments rest
          else
            match skip argumentCount rest with
            | some afterChildren => .mismatch afterChildren
            | none => .stuck
      | _ => .stuck
  | .tuple elementCount :: rest =>
      match unpackValues elementCount value with
      | some elements => matchList elements rest
      | none => .stuck
  | .uint256Word :: _ => .stuck

/-- A list of values against as many patterns at the head of a stream, left to right. -/
def matchValues (context : SourceSemantics.Context) :
    Nat → List Value → List MatchPatternInstruction → PatternResult
  | 0, _, _ => .stuck
  | _ + 1, [], instructions => .matched [] instructions
  | fuel + 1, value :: values, instructions =>
      match matchHead context (matchValues context fuel) (skipPatterns fuel) value
          instructions with
      | .matched headBindings afterHead =>
          match matchValues context fuel values afterHead with
          | .matched tailBindings rest => .matched (headBindings ++ tailBindings) rest
          | .mismatch rest => .mismatch rest
          | .stuck => .stuck
      | .mismatch afterHead =>
          match skipPatterns fuel values.length afterHead with
          | some rest => .mismatch rest
          | none => .stuck
      | .stuck => .stuck

/-- What a result of matching a list of values establishes. -/
def ListResultSound (context : SourceSemantics.Context) (values : List Value)
    (instructions : List MatchPatternInstruction) : PatternResult → Prop
  | .matched bindings rest =>
      PatternInstructionsMatch context values instructions bindings rest ∧
        PatternInstructionsSkip instructions values.length rest ∧
        ∀ otherBindings otherRest,
          PatternInstructionsMatch context values instructions otherBindings otherRest →
            otherRest = rest
  | .mismatch rest =>
      PatternInstructionsSkip instructions values.length rest ∧
        ∀ otherBindings otherRest,
          ¬ PatternInstructionsMatch context values instructions otherBindings otherRest
  | .stuck => True

/-- What a result of matching one value establishes. -/
def HeadResultSound (context : SourceSemantics.Context) (value : Value)
    (instructions : List MatchPatternInstruction) : PatternResult → Prop
  | .matched bindings rest =>
      PatternInstructionMatches context value instructions bindings rest ∧
        PatternInstructionSkips instructions rest ∧
        ∀ otherBindings otherRest,
          PatternInstructionMatches context value instructions otherBindings otherRest →
            otherRest = rest
  | .mismatch rest =>
      PatternInstructionSkips instructions rest ∧
        ∀ otherBindings otherRest,
          ¬ PatternInstructionMatches context value instructions otherBindings otherRest
  | .stuck => True

theorem matchHead_sound {context : SourceSemantics.Context}
    {matchList : List Value → List MatchPatternInstruction → PatternResult}
    {skip : Nat → List MatchPatternInstruction → Option (List MatchPatternInstruction)}
    (listSound : ∀ values instructions,
      ListResultSound context values instructions (matchList values instructions))
    (skipSound : ∀ count instructions rest, skip count instructions = some rest →
      PatternInstructionsSkip instructions count rest)
    (value : Value) (instructions : List MatchPatternInstruction) :
    HeadResultSound context value instructions
      (matchHead context matchList skip value instructions) := by
  unfold matchHead
  split
  · trivial
  · refine ⟨.wildcard, .wildcard, ?_⟩
    intro _ _ other
    cases other
    rfl
  · refine ⟨.binder, .binder, ?_⟩
    intro _ _ other
    cases other
    rfl
  · next expected rest =>
      split
      · next actual =>
          split
          · next same =>
              cases same
              refine ⟨.boolLiteral, .boolLiteral, ?_⟩
              intro _ _ other
              cases other
              rfl
          · next different =>
              refine ⟨.boolLiteral, ?_⟩
              intro _ _ other
              cases other
              exact different rfl
      · trivial
  · next source resolution rest =>
      split
      · next proves =>
          split
          · next expected found =>
              have constructs :=
                integerLiteralValue?_sound found (requirementProves_sound proves)
              split
              · next equal =>
                  cases scalarEqual?_eq equal
                  refine ⟨.integerLiteral constructs, .integerLiteral, ?_⟩
                  intro _ _ other
                  cases other
                  rfl
              · next different =>
                  refine ⟨.integerLiteral, ?_⟩
                  intro _ _ other
                  cases other with
                  | integerLiteral otherConstructs =>
                      exact scalarEqual?_ne different (otherConstructs.functional constructs)
              · trivial
          · trivial
      · trivial
  · next expected argumentCount rest =>
      split
      · next actual arguments =>
          split
          · next accepts =>
              obtain ⟨arity, agree⟩ := accepts
              have children := listSound arguments rest
              generalize matchList arguments rest = result at children ⊢
              cases result with
              | matched bindings afterChildren =>
                  obtain ⟨matched, skips, unique⟩ := children
                  refine ⟨.constructor (instantiationsAgree_iff.mp agree) arity matched,
                    .constructor (arity ▸ skips), ?_⟩
                  intro _ _ other
                  cases other with
                  | constructor _ _ otherChildren => exact unique _ _ otherChildren
              | mismatch afterChildren =>
                  obtain ⟨skips, none⟩ := children
                  refine ⟨.constructor (arity ▸ skips), ?_⟩
                  intro _ _ other
                  cases other with
                  | constructor _ _ otherChildren => exact none _ _ otherChildren
              | stuck => trivial
          · next different =>
              split
              · next afterChildren skipped =>
                  refine ⟨.constructor (skipSound _ _ _ skipped), ?_⟩
                  intro _ _ other
                  cases other with
                  | constructor agree arity _ =>
                      exact different ⟨arity, instantiationsAgree_iff.mpr agree⟩
              · trivial
      · trivial
  · next elementCount rest =>
      split
      · next elements unpacked =>
          obtain ⟨packs, length⟩ := unpackValues_sound unpacked
          have same : ∀ others : List Value, ValuesPack others value →
              others.length = elementCount → others = elements := by
            intro others otherPacks otherLength
            have otherUnpacked := unpackValues_complete otherPacks
            rw [otherLength, unpacked] at otherUnpacked
            exact (Option.some.inj otherUnpacked).symm
          have children := listSound elements rest
          generalize matchList elements rest = result at children ⊢
          cases result with
          | matched bindings afterChildren =>
              obtain ⟨matched, skips, unique⟩ := children
              refine ⟨.tuple packs length matched, .tuple (length ▸ skips), ?_⟩
              intro _ _ other
              cases other with
              | tuple otherPacks otherLength otherChildren =>
                  cases same _ otherPacks otherLength
                  exact unique _ _ otherChildren
          | mismatch afterChildren =>
              obtain ⟨skips, none⟩ := children
              refine ⟨.tuple (length ▸ skips), ?_⟩
              intro _ _ other
              cases other with
              | tuple otherPacks otherLength otherChildren =>
                  cases same _ otherPacks otherLength
                  exact none _ _ otherChildren
          | stuck => trivial
      · trivial
  · trivial

theorem matchValues_sound {context : SourceSemantics.Context} :
    ∀ (fuel : Nat) (values : List Value) (instructions : List MatchPatternInstruction),
      ListResultSound context values instructions (matchValues context fuel values instructions)
  | 0, _, _ => trivial
  | _ + 1, [], instructions => by
      refine ⟨.nil, .zero, ?_⟩
      intro _ _ other
      cases other
      rfl
  | fuel + 1, value :: values, instructions => by
      rw [matchValues]
      have head := matchHead_sound (context := context) (matchValues_sound fuel)
        (fun _ _ _ => skipPatterns_sound fuel) value instructions
      generalize matchHead context (matchValues context fuel) (skipPatterns fuel) value
        instructions = headResult at head ⊢
      cases headResult with
      | matched headBindings afterHead =>
          obtain ⟨headMatched, headSkips, headUnique⟩ := head
          have tail := matchValues_sound (context := context) fuel values afterHead
          simp only
          generalize matchValues context fuel values afterHead = tailResult at tail ⊢
          cases tailResult with
          | matched tailBindings rest =>
              obtain ⟨tailMatched, tailSkips, tailUnique⟩ := tail
              refine ⟨.cons headMatched tailMatched, .succ headSkips tailSkips, ?_⟩
              intro _ _ other
              cases other with
              | cons otherHead otherTail =>
                  cases headUnique _ _ otherHead
                  exact tailUnique _ _ otherTail
          | mismatch rest =>
              obtain ⟨tailSkips, tailNone⟩ := tail
              refine ⟨.succ headSkips tailSkips, ?_⟩
              intro _ _ other
              cases other with
              | cons otherHead otherTail =>
                  cases headUnique _ _ otherHead
                  exact tailNone _ _ otherTail
          | stuck => trivial
      | mismatch afterHead =>
          obtain ⟨headSkips, headNone⟩ := head
          simp only
          split
          · next rest skipped =>
              refine ⟨.succ headSkips (skipPatterns_sound fuel skipped), ?_⟩
              intro _ _ other
              cases other with
              | cons otherHead _ => exact headNone _ _ otherHead
          · trivial
      | stuck => trivial

/-! ## Arms -/

/-- What a pattern does on a value: `some (some bindings)` on a match, `some none` where it
has none, and `none` where neither is established. -/
def matchPattern? (context : SourceSemantics.Context) (pattern : TypedMatchPattern)
    (value : Value) : Option (Option (List (TypedBinder × Value))) :=
  match rootArity? context pattern.source pattern.resolution with
  | some rootArity =>
      match matchValues context
          (2 * (matchPatternResolutionInstructions pattern.resolution rootArity).length + 2)
          [value] (matchPatternResolutionInstructions pattern.resolution rootArity) with
      | .matched bindings [] => some (some bindings)
      | .mismatch [] => some none
      | _ => none
  | none => none

theorem matchPattern?_matches {context : SourceSemantics.Context}
    {pattern : TypedMatchPattern} {value : Value} {bindings : List (TypedBinder × Value)}
    (found : matchPattern? context pattern value = some (some bindings)) :
    PatternMatches context pattern value bindings := by
  unfold matchPattern? at found
  split at found
  · next rootArity arity =>
      have sound := matchValues_sound (context := context)
        (2 * (matchPatternResolutionInstructions pattern.resolution rootArity).length + 2)
        [value] (matchPatternResolutionInstructions pattern.resolution rootArity)
      split at found
      · next result =>
          cases found
          rw [result] at sound
          obtain ⟨matched, _, _⟩ := sound
          cases matched with
          | cons head tail =>
              cases tail
              rw [List.append_nil]
              exact .intro (rootArity?_sound _ arity) head
      · cases found
      · cases found
  · cases found

theorem matchPattern?_none {context : SourceSemantics.Context} {pattern : TypedMatchPattern}
    {value : Value} (found : matchPattern? context pattern value = some none) :
    PatternDoesNotMatch context pattern value := by
  unfold matchPattern? at found
  split at found
  · next rootArity arity =>
      have sound := matchValues_sound (context := context)
        (2 * (matchPatternResolutionInstructions pattern.resolution rootArity).length + 2)
        [value] (matchPatternResolutionInstructions pattern.resolution rootArity)
      split at found
      · cases found
      · next result =>
          rw [result] at sound
          obtain ⟨skips, none⟩ := sound
          refine .intro (rootArity?_sound _ arity) ⟨?_, ?_⟩
          · cases skips with
            | succ head tail =>
                cases tail
                exact head
          · intro bindings matched
            exact none _ _ (.cons matched .nil)
      · cases found
  · cases found

/-- The first arm whose pattern matches the value, after arms whose patterns have no match;
then the default body, if there is one. -/
def selectCase? (context : SourceSemantics.Context) (value : Value) :
    List TypedMatchCase → Option (List StatementId) → Option MatchCaseSelection
  | [], some body => some (.default body)
  | [], none => some .noBranch
  | arm :: rest, fallback =>
      match matchPattern? context arm.pattern value with
      | some (some bindings) => some (.arm arm.body bindings)
      | some none => selectCase? context value rest fallback
      | none => none

theorem selectCase?_sound {context : SourceSemantics.Context} {value : Value} :
    ∀ {cases : List TypedMatchCase} {fallback : Option (List StatementId)}
      {selection : MatchCaseSelection},
      selectCase? context value cases fallback = some selection →
        MatchCasesSelect context value cases fallback selection
  | [], some body, _, found => by
      cases found
      exact .default
  | [], none, _, found => by
      cases found
      exact .noBranch
  | arm :: rest, fallback, _, found => by
      rw [selectCase?] at found
      split at found
      · next bindings matched =>
          cases found
          exact .head (matchPattern?_matches matched)
      · next unmatched =>
          exact .tail (matchPattern?_none unmatched) (selectCase?_sound found)
      · cases found

end Solcore.Prove.Eval
