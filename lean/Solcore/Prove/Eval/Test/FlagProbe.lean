import Solcore.Prove.Eval
import Solcore.Test.SourceSemantics.FlagProbe

/-! The native Flag/Probe program runs with a competing default Flag row in its caller. -/
namespace Solcore.Prove.Eval.Test.FlagProbe

open Frontend SourceSemantics Dynamic

private def run : Option Value := do
  let .ok checked := _root_.Tests.FlagProbe.checked | none
  let p := Program.ofChecked checked
  let main ← p.functions.head?
  let flag ← p.signatures.traits.find? (·.name == "Flag")
  let rival ← p.signatures.implementations.find? (·.isDefault)
  let goal : ProgramPredicate := ⟨.declaration flag.id, .word, []⟩
  let caller := [(goal, TraitEvidence.implementation goal (.declaration rival.id) [])]
  let body : BodyInstance := ⟨declarationContext p.signatures main.body.owner [] []
    main.body.solvedRequirements, main.body.source, main.body.resultType⟩
  let .returned value _ _ ← invoke? p body caller [.word Core.Word.zero] {evm := default} | none
  return value

#guard match run with | some (.bool true) => true | _ => false

end Solcore.Prove.Eval.Test.FlagProbe
