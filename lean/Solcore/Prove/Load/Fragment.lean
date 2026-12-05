import Solcore.Prove.Load.Library
import Solcore.Prove.Load.Lookup

/-! The proof publisher's input, independent of the source of the program. -/

set_option autoImplicit false

namespace Solcore.Prove.Load
open Lean (Name)
open Frontend Frontend.SourceInference SourceSemantics

def libraryKey : Workspace.LibraryId → String
  | .standard => "std"
  | .main => "main"
  | .external name => "external." ++ name.segment.text

/-- A quotation key contains the entire declaration ID, including each path segment.
Library and segment components are separate even when their text coincides. -/
def idPlaceholder (id : Resolved.DeclarationId) : Name :=
  let lib := Name.str `_solcore_id (libraryKey id.moduleId.library)
  .num (id.moduleId.path.segments.foldl (fun n s => .str n s.text) lib) id.declarationIndex

def isIdPlaceholder : Name → Bool
  | .num parent _ => parent.getRoot == `_solcore_id
  | _ => false

/-- A producer supplies the public spellings, including generated implementation heads.
Method IDs are scoped to their implementation, separately from declaration IDs. -/
structure PublicNames where
  declarations : Array (String × Kind × Resolved.DeclarationId)
  methods : Array (String × ProgramImplMethodId)

/-- The input to publication. The prefix is identified by both its name and its content hash.
The representative module supports the existing single-module library API. -/
structure FragmentInfo where
  identity : LibraryIdentity
  dependency : Option LibraryIdentity
  module : Workspace.ModuleId
  names : PublicNames
  contracts : Array ContractInfo := #[]
  origins : Std.HashMap String BodyOrigin := {}
  leftOut : Array LeftOut := #[]

/-- Original occurrences and ledger identities indexed by their published positions. The
original node retains nested binder, pattern and arm spans as well as its outer span. -/
structure BodyPositions where
  inputs : List TypedBinder
  nodes : Array Node
  requirements : Array RequirementId

structure Fragment extends FragmentInfo where
  program : Program
  positions : Std.HashMap String BodyPositions := {}
  scope : IdScope := .declarations (names.declarations.toList.map (·.2.2))

/-- Adapt an already checked SAIL reading; omitted declarations keep their IDs. -/
def Fragment.ofLibrary (lib : Library) : Fragment :=
  let methods := lib.implementations.flatMap fun (owner, impl) =>
    let spellings := lib.methodFunctions.filter (·.2.1 == owner)
    (spellings.zip impl.methods.toArray).map fun ((name, _, _), m) => (name, m.id)
  { identity := lib.identity, dependency := lib.dependency, module := lib.module, scope := .module lib.module
    names := ⟨lib.ids, methods⟩
    program := ⟨lib.ownSignatures, lib.definitions.toList.map (·.2), lib.methods.toList.map (·.2)⟩
    contracts := lib.contracts, origins := lib.origins, leftOut := lib.leftOut }

private def named {α : Type} (xs : List α) (get : α → Except String String) :
    Except String (Array (String × α)) :=
  xs.toArray.mapM fun x => do return (← get x, x)

/-- Join public names by full identity, retaining the producer's catalog and body order. -/
def Fragment.entries (f : Fragment) : Except String NamedEntries := do
  let mut ids : Std.HashMap Name (String × Kind) := {}
  for (name, kind, id) in f.names.declarations do
    let key := idPlaceholder id
    if let some (other, _) := ids[key]? then throw s!"{other} and {name} share declaration ID {key}"
    ids := ids.insert key (name, kind)
  let nameOf (kind : Kind) (id : Resolved.DeclarationId) : Except String String := do
    let some (name, actual) := ids[idPlaceholder id]? | throw s!"unnamed {kind.word} {idPlaceholder id}"
    unless kind == actual do throw s!"{name} is named as {actual.word}, expected {kind.word}"
    return name
  let mut methodNames : Std.HashMap Name String := {}
  let methodKey := fun (m : ProgramImplMethodId) => Name.num (idPlaceholder m.implementation) m.methodIndex
  for (name, id) in f.names.methods do
    if methodNames.contains (methodKey id) then throw s!"duplicate method identity for {name}"
    methodNames := methodNames.insert (methodKey id) name
  let methodName (m : ProgramImplMethodId) : Except String String :=
    match methodNames[methodKey m]? with
    | some name => pure name
    | none => throw s!"unnamed method {methodKey m}"
  let sig := f.program.signatures
  let implementations ← named sig.implementations fun s => nameOf .implementation s.id
  let mut methodFunctions := #[]
  for (owner, impl) in implementations do
    for (m, i) in impl.methods.zipIdx do
      unless m.id == ⟨impl.id, i⟩ do throw s!"{owner}.{m.name} has an inconsistent method ID"
      methodFunctions := methodFunctions.push (← methodName m.id, owner, i)
  unless methodFunctions.size == f.names.methods.size do throw "named method without a signature"
  return {
    name := f.identity.name, hash := f.identity.hash, module := f.module, base := f.dependency.map (·.name)
    ids := f.names.declarations, methodFunctions, implementations
    contractSignatures := ← named sig.contracts (fun s => nameOf .contract s.id)
    traits := ← named sig.traits (fun s => nameOf .trait s.id)
    dataTypes := ← named sig.dataTypes (fun s => nameOf .data s.id)
    functions := ← named sig.functions (fun s => nameOf .function s.id)
    definitions := ← named f.program.functions (fun d => nameOf .function d.body.owner)
    methods := ← named f.program.methods (fun d => methodName d.id)
    contracts := f.contracts, origins := f.origins, leftOut := f.leftOut }

end Solcore.Prove.Load
