import Solcore.Prove.Load.Library
import Solcore.Prove.Load.Lookup
import Solcore.Prove.Eval.Labels

/-!
# Loading SAIL documents: labels

A literal pattern at a program's type, such as `case 1` on std's `uint256`, is a label: the
constant `fromInteger(1)`, matched as the structural pattern of its value
(`MatchPatternResolution.integerLiteralVia`). `readLibraryWithLabels` reads a document twice:

An expression literal at a closed program type, such as `let a: uint256 = 1`, is read the same way,
as the constant its `fromInteger` gives (`IntegerLiteralResolution.constant`).

1. The first reading leaves out each body with a label or such a literal, and asks for its value.
2. The evaluator runs each one's `fromInteger` in `Dynamic.comptimeProgram` of the program under
   the document extended by the first reading, from `Dynamic.labelHeap`, as `Eval.labelRun?`.
3. The second reading builds each label's pattern and each literal's constant from its value. One
   whose `fromInteger` has no value, or whose value is no pattern value or no constant, leaves its
   body out with the label or the literal and the reason. A match with a label whose arms, labels
   evaluated, do not cover its scrutinee's type by the frontend's coverage decision
   (`labelMatchCovers`) leaves its body out too.
4. Each label and each constant of a loaded body is checked on the loaded program by
   `Eval.labelChecks?` and `Eval.constantChecks?`, whose soundness gives the admission premises
   `Dynamic.LiteralLabelEvaluates` and `Dynamic.LiteralConstantEvaluates`.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)
open Solcore.Frontend
open Solcore.SourceSemantics

/-- A library's own program: its signatures and the bodies it loaded. -/
def NamedEntries.ownProgram (library : NamedEntries) : Program := {
  signatures := {
    functions := library.functions.toList.map (·.2)
    implRules := library.implementations.toList.map (·.2.implRule)
    traits := library.traits.toList.map (·.2)
    implementations := library.implementations.toList.map (·.2)
    dataTypes := library.dataTypes.toList.map (·.2) }
  functions := library.definitions.toList.map (·.2)
  methods := library.methods.toList.map (·.2) }

/-- Steps 2 to 4 after a first reading `first` that asks for labels: `base`'s program is
`baseProgram`. -/
def resolveLabels (baseProgram : Program) (base : Option Library) (json : Json) (first : Library)
    (fuel : Nat := defaultFuel) (profile : SourceProfile := .compiler) : D Library := do
  let run := Dynamic.comptimeProgram (baseProgram.extend first.ownProgram)
  let mut labels : Std.HashMap String (Except String Dynamic.Value) := {}
  for request in first.labelRequests do
    unless labels.contains request.key do
      let value : Except String Dynamic.Value :=
        match Eval.labelRun? run request.owner request.type (.decimal request.spelling)
            request.literal request.evidence with
        | .value value _ => .ok value
        | .failed reason => .error reason
      labels := labels.insert request.key value
  let second ← readLibrary base json fuel profile labels
  let loaded := baseProgram.extend second.ownProgram
  let loadedRun := Dynamic.comptimeProgram loaded
  let bodies : Std.HashMap String BodyDefinition := Std.HashMap.ofList
    (second.definitions.toList.map (fun (name, definition) => (name, definition.body)) ++
      second.methods.toList.map (fun (name, definition) => (name, definition.body)))
  for (name, use) in second.labelUses do
    let some body := bodies[name]? | bad s!"{name}: a label of a body that is not loaded"
    if let some reason := Eval.labelChecks? loaded loadedRun body use.type (.decimal use.spelling)
        use.literal use.evidence use.pattern then
      bad s!"{name}: the label {use.spelling} does not check on the loaded program: {reason}"
  for (name, use) in second.constantUses do
    let some body := bodies[name]? | bad s!"{name}: a literal of a body that is not loaded"
    if let some reason := Eval.constantChecks? loadedRun body (.decimal use.spelling)
        use.literal use.evidence use.constant then
      bad s!"{name}: the literal {use.spelling} does not check on the loaded program: {reason}"
  return second

/-- Read a library on `base`, whose program is `baseProgram`, with its labels' values. -/
def readLibraryWithLabels (baseProgram : Program) (base : Option Library) (json : Json)
    (fuel : Nat := defaultFuel) (profile : SourceProfile := .compiler) : D Library := do
  let first ← readLibrary base json fuel profile
  if first.labelRequests.isEmpty then return first
  resolveLabels baseProgram base json first fuel profile

end Solcore.Prove.Load
