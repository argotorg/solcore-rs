import Solcore.Prove.Eval.Survey
import Solcore.Prove.Eval.Test.Loaded

/-! Rerun with `lake env lean Solcore/Prove/Eval/Test/StdSurvey.lean`. One vote per
definition per reason, including its own nodes in every arm and loop. -/

namespace Solcore.Prove.Eval.Test.StdSurvey

open Survey Loaded

def rows (named : NamedProgram) : List (String × List Finding) :=
  let p := named.program
  (named.functions.zip (p.functions.map (scanFunction p))) ++
    (named.methods.zip (p.methods.map (scanMethod p)))

def report (label : String) (all : List (String × List Finding)) : IO Unit := do
  IO.println s!"{label} ({all.length} bodies)"
  let found := (all.flatMap Prod.snd).eraseDups
  for reason in found do
    let names := (all.filter (fun row => row.2.contains reason)).map Prod.fst
    let reasonName := match reason with
      | .refused why => s!"notCovered {why}"
      | .failed why => s!"failed {why}"
      | .conditional why => s!"conditional {why}"
      | .incomplete why => s!"survey incomplete ({why})"
      | .dictionary => "dispatch requiring specialization or a dictionary"
    IO.println s!"  {reasonName} | {names.length} | {String.intercalate ", " (names.take 3)}"

#eval show Lean.CoreM Unit from do
  let ps ← programs
  let std := rows ps.std
  let own := std.filter (·.1.startsWith "std:")
  report "std, own" own
  report "Sol.Std.program" std
  report "Sol.Main.program" (rows ps.main)
  let failed := own.filter fun (_, findings) => findings.contains (.failed "dictionary of a body")
  -- rval requires RVA, and the mapping's store requires CanWrite of a storage mapping. std
  -- implements neither.
  unless failed.map Prod.fst == ["std:std.rval",
      "std:std.impl#CanStore<storage(mapping($0,$1)),storage(mapping($0,$1))>.store"] do
    throwError "unexpected std bodies with unsatisfied dictionaries: {failed.map Prod.fst}"

end Solcore.Prove.Eval.Test.StdSurvey
