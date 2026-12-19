import Solcore.Prove.Load.Canonical
import Solcore.Prove.Load.Admission
import Solcore.SourceSemantics.ProgramCheckingSoundness

/-! Publish a checked native source fragment using the same interface as a SAIL reading. -/

namespace Solcore.Prove.Load
open Lean Elab Command
open Frontend SourceSemantics

/-- A workspace check may include the imported prefix. Remove just those entries before
appending the suffix. Method definitions still contain the full rule list used to check
their headers. Unknown declarations remain visible to the public-name check. -/
private def ownProgram (program : Program) (imported : Std.HashSet Name) : Program :=
  let own := fun id => !imported.contains (idPlaceholder id)
  let s := program.signatures
  { signatures := {
      functions := s.functions.filter (own ·.id)
      implRules := s.implRules.filter fun rule => match rule.id with
        | .declaration id => own id
        | .builtin _ => true
      traits := s.traits.filter (own ·.id)
      implementations := s.implementations.filter (own ·.id)
      dataTypes := s.dataTypes.filter (own ·.id)
      contracts := s.contracts.filter (own ·.id) }
    functions := program.functions.filter (own ·.body.owner)
    methods := program.methods.filter (own ·.id.implementation) }

/-- Preserve the new declarations and their order. A published method takes its header evidence
from the caller's, as a SAIL reading's does (`.primarySuffix`), and an instantiation lists its
substitution in its function's parameter order, as a SAIL document does (`declaredOrder`). The prefix supplies the
identities and spellings already in the loaded program. -/
def Fragment.ofChecked (info : FragmentInfo) (checked : CheckedProgram)
    (prefixEntries : Array NamedEntries := #[])
    (resolve : String → BodyDefinition → Except String (Except String BodyDefinition) :=
      fun _ body => .ok (.ok body)) : Except String Fragment := do
  let mut importedIds := {}
  let mut importedFunctions := #[]
  for lib in prefixEntries do
    for (_, _, id) in lib.ids do importedIds := importedIds.insert (idPlaceholder id)
    importedFunctions := importedFunctions ++ lib.functions.map (·.2)
  let program := ownProgram (Program.ofChecked checked) importedIds
  let f : Fragment := { info with program }
  let entries ← f.entries
  let functions := (importedFunctions ++ f.program.signatures.functions.toArray).foldl
    (fun (m : Std.HashMap Name String) s => m.insert (idPlaceholder s.id) s.name) {}
  let parameters := (importedFunctions ++ f.program.signatures.functions.toArray).foldl
    (fun (m : Std.HashMap Name (List TypeSystem.TypeParameterId)) s =>
      m.insert (idPlaceholder s.id) s.scheme.parameters) {}
  let prepare (name : String) (body : BodyDefinition) :=
    (canonicalBody (fun id => functions[idPlaceholder id]?) body
      (fun id => parameters[idPlaceholder id]?)).mapError fun e => s!"{name}: {e}"
  let mut positions := {}
  let mut definitions := #[]
  let mut methods := #[]
  let mut leftOut := f.leftOut
  for (name, fn) in entries.definitions do
    match ← resolve name fn.body with
    | .error reason => leftOut := leftOut.push { name, what := "body", reason }
    | .ok body =>
      let canonical ← prepare name body
      definitions := definitions.push { fn with body := canonical.body }
      positions := positions.insert name canonical.positions
  for (name, m) in entries.methods do
    match ← resolve name m.body with
    | .error reason => leftOut := leftOut.push { name, what := "body", reason }
    | .ok body =>
      let canonical ← prepare name body
      methods := methods.push { m with body := canonical.body, headerRecipe := .primarySuffix }
      positions := positions.insert name canonical.positions
  return { f with positions, leftOut, program := { f.program with
    functions := definitions.toList, methods := methods.toList } }

/-- The native producer's prefix manifests in published order, from the first library to the base. -/
def prefixEntries (base : Option Loaded) : CommandElabM (Array NamedEntries) := do
  let mut imported := #[]
  if let some lower := base then
    let entries := libraries.getState (← getEnv)
    for ns in lower.under.push lower.namespaceName do
      let some lib := entries.find? (·.namespaceName == ns) | throwError "missing loaded prefix {ns}"
      imported := imported.push lib.library
  return imported

/-- The command-level boundary for a native producer, including the ordinary catalog
certificate or diagnostic. The caller supplies the checked suffix and its dependency pin. -/
def publishChecked (id : Ident) (info : FragmentInfo) (checked : CheckedProgram)
    (base : Option Loaded := none) (directory : Option System.FilePath := none)
    (complete : Fragment → Array NamedEntries → Fragment := fun fragment _ => fragment)
    (resolve : String → BodyDefinition → Except String (Except String BodyDefinition) :=
      fun _ body => .ok (.ok body)) : CommandElabM Unit := do
  let imported ← prefixEntries base
  let fragment ← ofExcept (Fragment.ofChecked info checked imported resolve)
  publish id (complete fragment imported) base directory
  certify id

end Solcore.Prove.Load
