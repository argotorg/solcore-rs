import Solcore.Prove.Eval.Test.Methods

/-!
# Test: an implementation with a type parameter that its head does not name

```
trait Carrier<a, b> { }
impl Carrier<word, bool> { }
trait Pick<a> { function pick(x: a, d: word) returns (word); }
impl<t, u> Pick<(t, word)> where t: Carrier<u> {
  function pick(x: (t, word), d: word) returns (word) { return d; }
}
```

The frontend refuses the second implementation of `Pick`, and a loaded program can have
implementations of this shape. The goal `(word, word): Pick` gives `t := word` by the head; `u := bool` comes
from the goal of the evidence's premise, `word: Carrier<bool>`. The facts are by `rfl`: the
evidence is valid, the substitution is found, the call selects the method's body at both
replacements, and the body runs.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Phantom

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic
open Solcore.Prove.Eval.Test.Methods (span traitSyntax traitMethodSyntax implSyntax
  implMethodSyntax binder)

/-! ## The catalog -/

def declaration (index : Nat) : Resolved.DeclarationId :=
  ⟨⟨.main, ⟨[⟨"phantom", by decide⟩], by decide⟩⟩, index⟩

def carrierTraitId : Resolved.DeclarationId := declaration 1
def carrierImplId : Resolved.DeclarationId := declaration 2
def pickTraitId : Resolved.DeclarationId := declaration 3
def pickImplId : Resolved.DeclarationId := declaration 4
def callerId : Resolved.DeclarationId := declaration 5

/-- `subject: Carrier<other>`. -/
def carrierGoal (subject other : TypeSystem.Ty) : ProgramPredicate :=
  { trait := .declaration carrierTraitId, subject, arguments := [other] }

/-- `subject: Pick`. -/
def pickGoal (subject : TypeSystem.Ty) : ProgramPredicate :=
  { trait := .declaration pickTraitId, subject, arguments := [] }

/-- The parameter that the head of `Pick`'s implementation names. -/
def t : TypeSystem.TypeParameterId := ⟨pickImplId, 0⟩

/-- The parameter that only the premise names. -/
def u : TypeSystem.TypeParameterId := ⟨pickImplId, 1⟩

def carrierTrait : ProgramTraitSignature :=
  { id := carrierTraitId, name := "Carrier"
    parameters := [⟨carrierTraitId, 0⟩, ⟨carrierTraitId, 1⟩], wherePredicates := []
    methods := [], source := traitSyntax "Carrier" }

def pickTrait : ProgramTraitSignature :=
  { id := pickTraitId, name := "Pick", parameters := [⟨pickTraitId, 0⟩], wherePredicates := []
    methods :=
      [{ id := ⟨pickTraitId, 0⟩, name := "pick"
         parameters := [⟨"x", .parameter ⟨pickTraitId, 0⟩, false⟩, ⟨"d", .word, false⟩]
         returnTypes := [.word], returnComptime := false, wherePredicates := []
         source := traitMethodSyntax "pick" }]
    source := traitSyntax "Pick" }

def carrierImpl : ProgramImplementationSignature :=
  { id := carrierImplId, parameters := [], head := carrierGoal .word .bool
    wherePredicates := [], methods := [], source := implSyntax "Carrier" }

def pickMethod : ProgramImplMethodSignature :=
  { id := ⟨pickImplId, 0⟩, traitMethod := ⟨pickTraitId, 0⟩, name := "pick"
    parameters := [⟨"x", .product (.parameter t) .word, false⟩, ⟨"d", .word, false⟩]
    returnTypes := [.word], returnComptime := false, wherePredicates := []
    source := implMethodSyntax "pick" }

def pickImpl : ProgramImplementationSignature :=
  { id := pickImplId, parameters := [t, u], head := pickGoal (.product (.parameter t) .word)
    wherePredicates := [carrierGoal (.parameter t) (.parameter u)]
    methods := [pickMethod], source := implSyntax "Pick" }

def signatures : ProgramSignatures :=
  { functions := [], implRules := [carrierImpl.implRule, pickImpl.implRule]
    traits := [carrierTrait, pickTrait], implementations := [carrierImpl, pickImpl] }

/-! ## The body of `pick` -/

def pickD : ExpressionNode :=
  { id := ⟨⟨pickImplId, 0⟩⟩, span, type := .word
    form := .reference "d" (.local ⟨pickImplId, 1⟩) }

def pickReturn : StatementNode :=
  { id := ⟨⟨pickImplId, 1⟩⟩, span, type := .word
    form := .returnStmt (some ⟨⟨pickImplId, 0⟩⟩) }

def pickSource : TypedSource :=
  { owner := pickImplId
    inputs := [binder pickImplId 0 "x" (.product (.parameter t) .word),
      binder pickImplId 1 "d" .word]
    roots := [.statement ⟨⟨pickImplId, 1⟩⟩]
    nodes := [.expression pickD, .statement pickReturn] }

def pickDefinition : MethodDefinition :=
  { id := ⟨pickImplId, 0⟩
    body :=
      { owner := pickImplId
        type := .function (.product (.product (.parameter t) .word) .word) .word
        resultType := .word, solvedRequirements := [], source := pickSource } }

def program : SourceSemantics.Program :=
  { signatures, functions := [], methods := [pickDefinition] }

/-! ## A caller's requirement, and what it selects -/

/-- The closed evidence of `word: Carrier<bool>`. -/
def carrierEvidence : TraitEvidence :=
  .implementation (carrierGoal .word .bool) (.declaration carrierImplId) []

/-- The closed evidence of `(word, word): Pick`, on the premise `word: Carrier<bool>`. -/
def pickEvidence : TraitEvidence :=
  .implementation (pickGoal (.product .word .word)) (.declaration pickImplId) [carrierEvidence]

/-- The requirement of a caller of `Pick.pick` at `(word, word)`. -/
def callerRequirement : SolvedRequirement :=
  { id := ⟨0⟩, predicate := pickGoal (.product .word .word)
    evidence := .implementation
      (.byImpl (pickGoal (.product .word .word)) (.declaration pickImplId)
        [.byImpl (carrierGoal .word .bool) (.declaration carrierImplId) []]) }

/-- The context of the caller: no assumptions, and the one requirement. -/
def callerContext : SourceSemantics.Context :=
  declarationContext signatures callerId [] [] [callerRequirement]

def pickEntry : MethodEntry := ⟨pickImpl, pickTrait, pickMethod, pickDefinition⟩

/-- `pick` at `t := word` and `u := bool`. -/
def pickInstance : BodyInstance := methodBodyInstance program pickEntry [(t, .word), (u, .bool)]

/-- The dictionary of `pick`'s body: its premise at both replacements. -/
def pickDictionary : EvidenceEnvironment := [(carrierGoal .word .bool, carrierEvidence)]

/-- The tree proves its goal: the rule is instantiated at `t := word` by its head and at
`u := bool` by its premise. -/
theorem evidence_valid :
    evidenceValid [] signatures.implRules (pickGoal (.product .word .word)) pickEvidence =
      true := rfl

/-- The head alone gives no replacement for `u`. -/
theorem head_alone :
    implementationSubstitution? pickImpl (pickGoal (.product .word .word)) [] = none := rfl

theorem head_and_premise :
    implementationSubstitution? pickImpl (pickGoal (.product .word .word))
        [carrierGoal .word .bool] =
      some [(t, .word), (u, .bool)] := rfl

/-- The call selects the body of `pick` at both replacements, under its premise. -/
theorem pick_selects :
    selectMethod? program callerContext [] "pick" [] [⟨0⟩] =
      some (pickInstance, pickDictionary) := by rfl

/-- The judgment of the semantics for the selection. -/
theorem pick_selected :
    ∃ traitName, MethodSelected program callerContext [] traitName "pick" [] [⟨0⟩] pickInstance
      pickDictionary :=
  selectMethod?_sound pick_selects

/-- The heap that the run starts from. -/
def start : Heap := ⟨[], default⟩

-- The selected body runs: `pick((1, 2), 7)` returns `7`.
#guard match invoke? program pickInstance pickDictionary
    [.product (.word (Core.Word.ofNatModulo 1)) (.word (Core.Word.ofNatModulo 2)),
      .word (Core.Word.ofNatModulo 7)] start with
  | some (.returned (.word value) _ _) => value == Core.Word.ofNatModulo 7
  | _ => false

end Solcore.Prove.Eval.Test.Phantom
