import Solcore.Prove.Load.Fragment
import Solcore.Frontend.Prepared

/-! The public names of a checked native program, spelled as in the Rust compiler's SAIL output.
A native library thus publishes the same constants as a SAIL reading of the same sources.

A name is `library:module.path.item`. An impl's item is `impl#Trait<self,arguments>`, each type
as the writer prints an impl head: a type parameter of the impl is `$i` by its position, a type
applied to arguments is `name(arguments)`, a pair `(left,right)`, the unit `()`, a function type
`fn(parameter)->result`. An impl's method is the impl's name, a dot and the method's name. A
function that has a data type's or a trait's name in the same module is that name with
`.function` after it, as the loader names it (`sharedFunctionName`). -/

set_option autoImplicit false

namespace Solcore.Prove.Load.NativeNames
open Lean (Name)
open Frontend TypeSystem

/-- A library as the writer spells it: `main`, `std`, or an external library's own name. -/
def libraryName : Workspace.LibraryId → String
  | .standard => "std"
  | .main => "main"
  | .external name => name.segment.text

/-- `library:module.path`. -/
def modulePrefix (module : Workspace.ModuleId) : String :=
  libraryName module.library ++ ":" ++ ".".intercalate (module.path.segments.map (·.text))

/-- The name of an item of a declaration's module, its path inside the module given by parts. -/
def qualify (id : Resolved.DeclarationId) (parts : List String) : String :=
  modulePrefix id.moduleId ++ "." ++ ".".intercalate parts

/-- A builtin type constructor as the writer prints it. -/
def builtinType : BuiltinType → Except String String
  | .unit => pure "()"
  | .bool => pure "bool"
  | .word => pure "word"
  | .integer => pure "integer"
  | .string => pure "string"
  | .fixed type => pure type.name
  | .memoryArray => pure "array"
  | .arraySlice => pure "arraySlice"
  | .memref => pure "memref"
  | .arrayObject => throw "a memory array's heap cell in an impl head"

/-- A type of an impl's head as the writer prints it. `parameters` are the impl's own, in
order; `typeName` gives a declared type's name. -/
def headType (typeName : Resolved.DeclarationId → Except String String)
    (parameters : List TypeParameterId) : Ty → Except String String
  | .parameter p => match parameters.idxOf? p with
    | some i => pure s!"${i}"
    | none => throw s!"a type parameter of declaration {p.owner.declarationIndex} in an impl head"
  | .constructor (.builtin b) => builtinType b
  | .constructor (.declaration id) => typeName id
  | .application function argument => do
    let f ← headType typeName parameters function
    let a ← headType typeName parameters argument
    -- An application's spelling ends in its closing parenthesis; one more argument goes before it.
    match function with
    | .application .. => pure ((f.dropEnd 1).toString ++ "," ++ a ++ ")")
    | _ => pure (f ++ "(" ++ a ++ ")")
  | .product left right => do
    pure s!"({← headType typeName parameters left},{← headType typeName parameters right})"
  | .mapping key value => do
    pure s!"mapping({← headType typeName parameters key},{← headType typeName parameters value})"
  | .proxy inner => do pure s!"Proxy({← headType typeName parameters inner})"
  | .function parameter result => do
    pure s!"fn({← headType typeName parameters parameter})->{← headType typeName parameters result}"
  | .comptime inner => do pure s!"comptime({← headType typeName parameters inner})"
  | .variable _ => throw "a type variable in an impl head"
  | .error => throw "an error type in an impl head"

/-- The names of a program's declarations by identity. -/
structure Index where
  data : Std.HashMap Name String := {}
  traits : Std.HashMap Name String := {}

def Index.ofSignatures (signatures : ProgramSignatures) (inherited : Index := ⟨{}, {}⟩) : Index :=
  { data := signatures.dataTypes.foldl (fun m d => m.insert (idPlaceholder d.id) d.name) inherited.data
    traits := signatures.traits.foldl (fun m t => m.insert (idPlaceholder t.id) t.name) inherited.traits }

/-- A declared type's name at a use: the declaration's own name, which the writer prints
without its module. -/
def Index.typeName (index : Index) (id : Resolved.DeclarationId) : Except String String :=
  match index.data[idPlaceholder id]? with
  | some name => pure name
  | none => throw s!"no data type has declaration {idPlaceholder id}"

def Index.traitName (index : Index) : ProgramTraitId → Except String String
  | .builtin .int => pure "Int"
  | .declaration id => match index.traits[idPlaceholder id]? with
    | some name => pure name
    | none => throw s!"no trait has declaration {idPlaceholder id}"

/-- `Trait<self,arguments>`, the item of an impl after `impl#`. -/
def implHead (index : Index) (impl : ProgramImplementationSignature) : Except String String := do
  let types ← (impl.head.subject :: impl.head.arguments).mapM
    (headType index.typeName impl.parameters)
  return s!"{← index.traitName impl.head.trait}<{",".intercalate types}>"

/-- A declaration the checked program does not name by its source, such as a generated impl:
its path inside its module, and for an impl its methods' names in order. -/
structure Generated where
  path : List String
  kind : Kind
  id : Resolved.DeclarationId
  methods : List String := []

/-- The generated impls of a prepared module, under the paths the preparation gives them: a
derived `Generic` impl is `impl#Generic` under its data type, as the writer names an impl it
derives, and a dispatch name's `SigString` impl is named by its head. An ABI implementation carries its methods
directly. Other generated methods have their own rows below their impl. -/
def generatedImpls (m : Prepared.Module) : List Generated :=
  m.declarations.filterMap fun d => do
    let some kind := d.origin.key.generated | none
    let id ← m.declarationId? d.origin.key
    if let .derivedAbi plan := d.head then
      let methods := (Prepared.DerivedAbi.impl plan).value.methods.map
        (·.value.declaration.value.signature.name.value)
      return { path := d.path, kind := .implementation, id, methods }
    guard (kind == .genericImpl || kind == .sigStringImpl)
    let methods := m.declarations.filterMap fun e => do
      guard (e.origin.key.generated.isSome && e.path.dropLast == d.path)
      e.path.getLast?
    return { path := d.path, kind := .implementation, id, methods }

/-- The public names of the declarations `own` accepts, in the order data types, traits,
impls, functions, contracts, each in the program's order. Generated declarations take the path
given for them; an impl among them names its methods as a written impl does. `inherited`
holds the names of the types and traits of the program's prefix. -/
def publicNames (signatures : ProgramSignatures) (own : Resolved.DeclarationId → Bool)
    (generated : List Generated := []) (inherited : Index := ⟨{}, {}⟩) : Except String PublicNames := do
  let index := Index.ofSignatures signatures inherited
  let generatedPath : Std.HashMap Name (List String) :=
    generated.foldl (fun m g => m.insert (idPlaceholder g.id) g.path) {}
  let mut declarations : Array (String × Kind × Resolved.DeclarationId) := #[]
  let mut methods : Array (String × ProgramImplMethodId) := #[]
  -- The names of the program's data types and traits, which a function of the same name leaves to
  -- them whether or not `own` accepts them, so a function's name does not depend on the selection.
  let mut typeNames : Std.HashSet String := {}
  for d in signatures.dataTypes do
    let name := qualify d.id [d.name]
    typeNames := typeNames.insert name
    if own d.id then declarations := declarations.push (name, .data, d.id)
  for t in signatures.traits do
    let name := qualify t.id [t.name]
    typeNames := typeNames.insert name
    if own t.id then declarations := declarations.push (name, .trait, t.id)
  -- Number written heads in source order, before selecting the published subset.
  -- A generated implementation already has a distinct path under its owner.
  let mut counts : Std.HashMap String Nat := {}
  let mut printed : Std.HashMap Name String := {}
  let modules := (signatures.implementations.map (·.id.moduleId)).eraseDups
  for owner in modules do
    let rows := signatures.implementations.filter (·.id.moduleId == owner)
    if !rows.any (own ·.id) then continue
    for impl in rows.mergeSort (fun a b => a.id.declarationIndex ≤ b.id.declarationIndex) do
      let key := idPlaceholder impl.id
      if let some path := generatedPath[key]? then
        printed := printed.insert key (qualify impl.id path)
      else
        let base := qualify impl.id ["impl#" ++ (← implHead index impl)]
        let ordinal := counts.getD base 0
        counts := counts.insert base (ordinal + 1)
        printed := printed.insert key (if ordinal == 0 then base else base ++ "#" ++ toString ordinal)
  for impl in signatures.implementations.filter (own ·.id) do
    let some name := printed[idPlaceholder impl.id]? | throw "missing public impl name"
    declarations := declarations.push (name, .implementation, impl.id)
    for m in impl.methods do methods := methods.push (name ++ "." ++ m.name, m.id)
  for f in signatures.functions.filter (own ·.id) do
    let name := match generatedPath[idPlaceholder f.id]? with
      | some path => qualify f.id path
      | none => qualify f.id [f.name]
    let name := if typeNames.contains name then sharedFunctionName name else name
    declarations := declarations.push (name, .function, f.id)
  for c in signatures.contracts.filter (own ·.id) do
    declarations := declarations.push (qualify c.id [c.name], .contract, c.id)
  let named : Std.HashSet Name := declarations.foldl (fun s (_, _, id) => s.insert (idPlaceholder id)) {}
  -- A generated declaration the checked program does not hold yet keeps its name and, for an
  -- impl, its methods' names at their positions.
  for g in generated do
    unless named.contains (idPlaceholder g.id) do
      let name := qualify g.id g.path
      declarations := declarations.push (name, g.kind, g.id)
      for (m, i) in g.methods.zipIdx do methods := methods.push (name ++ "." ++ m, ⟨g.id, i⟩)
  return ⟨declarations, methods⟩

end Solcore.Prove.Load.NativeNames
