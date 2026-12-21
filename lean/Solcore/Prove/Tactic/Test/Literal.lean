import Solcore.Prove.Tactic.Prepare.Forms

/-! `solcore_prepare`'s check that a match arm's integer literal has a value at its type
(`literalFacts` with `required`), on hand-built data. No loaded document reaches it:
`Load/Body.lean`'s `readPattern` reads a literal pattern that carries evidence as a label, whose
leaves are at `word` or `integer`, and `literalRow` refuses one without evidence at a type other
than `word` or `integer` ("a literal without evidence at a type that is neither word nor
integer"), where every literal has a value. Here the literal `1` is resolved at `bool`, whose
`Int` requirement holds by an assumption, so the evidence fact is proved and the value check
alone fails. -/
namespace Solcore.Prove.Tactic.Test.Literal
open Lean Meta Elab
open Frontend Frontend.SourceInference TypeSystem

def predicate : ProgramPredicate :=
  ProgramSignatures.builtinIntPredicate (.constructor (.builtin .bool))

def context : SourceSemantics.Context :=
  { SourceSemantics.Context.ofSignatures ⟨[], [], [], [], [], []⟩ with
    assumptions := [predicate]
    solvedRequirements := [⟨⟨0⟩, predicate, .assumption predicate⟩] }

def resolution : IntegerLiteralResolution := ⟨1, .constructor (.builtin .bool), ⟨0⟩, none⟩

def literal : Syntax.CoreLiteralValue := .decimal "1"

/--
error: solcore_prepare: a match arm's integer literal has no value at this type:
  Eval.integerLiteralValue? literal resolution
-/
#guard_msgs in
run_meta
  withLocalDeclD `tail (mkConst ``SourceSemantics.Program) fun tail => do
    let family : Prepare.Family := { base := tail, tail, program := tail }
    discard <| (Prepare.literalFacts `Solcore.Prove.Tactic.Test.Literal.arm.evidence
      `Solcore.Prove.Tactic.Test.Literal.arm (mkConst ``context) (mkConst ``literal)
      (mkConst ``resolution) (required := true)).run family

end Solcore.Prove.Tactic.Test.Literal
