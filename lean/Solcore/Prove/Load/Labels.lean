import Solcore.Prove.Load.Library
import Solcore.Prove.Load.Lookup
import Solcore.Prove.Eval.Labels

/-!
# Loading SAIL documents: labels

A literal pattern at a program's type, such as `case 1` on std's `uint256`, is a label: the
constant `fromInteger(1)`, matched as the structural pattern of its value
(`MatchPatternResolution.integerLiteralVia`). `readLibraryWithLabels` reads a document twice:

1. The first reading leaves out each body with a label, and asks for the label's value.
2. The evaluator runs each label's `fromInteger` on the program under the document extended by the
   first reading, from `Dynamic.labelHeap`, as `Eval.labelRun?`.
3. The second reading builds each label's pattern from its value. A label whose `fromInteger` has
   no value, or whose value is no pattern value, leaves its body out with the label and the
   reason.
4. Each label of a loaded body is checked on the loaded program by `Eval.labelChecks?`, whose
   soundness gives the admission premise `Dynamic.LiteralLabelEvaluates`.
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
  let program := baseProgram.extend first.ownProgram
  let mut labels : Std.HashMap String (Except String Dynamic.Value) := {}
  for request in first.labelRequests do
    unless labels.contains request.key do
      let value : Except String Dynamic.Value :=
        match Eval.labelRun? program request.owner request.type (.decimal request.spelling)
            request.literal request.evidence with
        | .value value _ => .ok value
        | .failed reason => .error reason
      labels := labels.insert request.key value
  let second ← readLibrary base json fuel profile labels
  let loaded := baseProgram.extend second.ownProgram
  let bodies : Std.HashMap String BodyDefinition := Std.HashMap.ofList
    (second.definitions.toList.map (fun (name, definition) => (name, definition.body)) ++
      second.methods.toList.map (fun (name, definition) => (name, definition.body)))
  for (name, use) in second.labelUses do
    let some body := bodies[name]? | bad s!"{name}: a label of a body that is not loaded"
    if let some reason := Eval.labelChecks? loaded body use.type (.decimal use.spelling)
        use.literal use.evidence use.pattern then
      bad s!"{name}: the label {use.spelling} does not check on the loaded program: {reason}"
  return second

/-- Read a library on `base`, whose program is `baseProgram`, with its labels' values. -/
def readLibraryWithLabels (baseProgram : Program) (base : Option Library) (json : Json)
    (fuel : Nat := defaultFuel) (profile : SourceProfile := .compiler) : D Library := do
  let first ← readLibrary base json fuel profile
  if first.labelRequests.isEmpty then return first
  resolveLabels baseProgram base json first fuel profile

end Solcore.Prove.Load
