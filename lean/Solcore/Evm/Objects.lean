import Solcore.Evm.Opcode

/-!
# The object builtins

`datasize`, `dataoffset`, `setimmutable`, `loadimmutable` and `linkersymbol` take a label and
read the frame's object view; `datacopy` takes words and is `Opcode.run`'s. Before a rule reads
the view, `ObjectView.check` validates it and checks that it is the running code's, so a rule
needs no premise about where the view came from. A frame without a view refuses each of the
five when it is reached. Main declarations: `ObjectView.check`, `ObjectView.patch`,
`Opcode.runSymbol`.
-/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)

/-- `size` bytes from `offset`, short at the end of `bytes`. -/
def byteSlice (bytes : Bytes) (offset size : Nat) : Bytes := (bytes.drop offset).take size

namespace ObjectView

/-- Each two of the ranges `(first, width)` are apart. -/
def apart : List (Nat × Nat) → Bool
  | [] => true
  | (p, n) :: rest => rest.all (fun (q, m) => p + n ≤ q || q + m ≤ p) && apart rest

/-- Each two labels' extents are the same, apart, or one of them empty: two equal children or
data items may share one extent. -/
def aliasedOrApart : List CodeImage.Extent → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun d => d == e || e.size == 0 || d.size == 0 ||
      e.offset + e.size ≤ d.offset || d.offset + d.size ≤ e.offset) && aliasedOrApart rest

private def holes (sites : List Immutable) (width : Nat) : List (Nat × Nat) :=
  sites.flatMap fun i => i.sites.map (·, width)

/-- The view is well formed: labels are unique within the section, distinct from its name,
inside it, and each two the same or apart; a data item holds its exact bytes; relocations lie inside the
section and apart; a library's bytes are its address; patch sites lie inside the template. -/
def validate (v : ObjectView) : Except String Unit := do
  let bytes := v.image.bytes
  unless bytes.length < wordModulus do throw "section exceeds the word address space"
  let names := v.image.embeds.map (·.name) ++ v.data.map (·.name)
  unless CodeImage.unique names do throw "duplicate object or data label"
  for name in names do
    if v.image.path.getLast? == some name then throw s!"label shadows its section: {name}"
  let extents := v.image.embeds.map (·.toExtent) ++
    v.data.map fun d => ⟨d.offset, d.bytes.length⟩
  unless extents.all (fun e => e.offset + e.size ≤ bytes.length) do
    throw "label outside its section"
  unless aliasedOrApart extents do throw "partially overlapping labels"
  for d in v.data do
    unless byteSlice bytes d.offset d.bytes.length == d.bytes do throw s!"data differs: {d.name}"
  unless CodeImage.unique (v.immutables.map (·.key)) && CodeImage.unique (v.links.map (·.name)) do
    throw "duplicate immutable or library"
  let relocations := holes v.immutables 32 ++ v.links.flatMap fun l => l.sites.map (·, 20)
  unless relocations.all (fun (p, n) => p + n ≤ bytes.length) do
    throw "relocation outside its section"
  unless apart relocations do throw "overlapping relocations"
  for l in v.links do
    unless l.address.val < 2 ^ 160 do throw s!"library address exceeds 160 bits: {l.name}"
    unless l.sites.all (fun p => byteSlice bytes p 20 == (wordBytes l.address).drop 12) do
      throw s!"library bytes differ from its address: {l.name}"
  match v.template with
  | none => unless v.patches.isEmpty do throw "patch table without a template"
  | some name =>
    let some child := v.image.embeds.find? (·.name == name) | throw s!"unknown template {name}"
    unless CodeImage.unique (v.patches.map (·.key)) do throw "duplicate patched immutable"
    let sites := holes v.patches 32
    unless sites.all (fun (p, n) => p + n ≤ child.size) do throw "patch outside its template"
    unless apart sites do throw "overlapping patch sites"

/-- The running code is the section's: in creation its bytes and then any constructor
arguments; at runtime exactly its bytes outside the immutables' sites, each key's sites
holding one value. -/
def attach (v : ObjectView) (code : Bytes) : Except String Unit := do
  let bytes := v.image.bytes
  unless code.length < wordModulus do throw "running code exceeds the word address space"
  match v.phase with
  | .creation =>
    unless bytes.length ≤ code.length do throw "running code is shorter than its section"
  | .runtime =>
    unless code.length == bytes.length do throw "running code differs in size from its section"
  let sites := v.immutables.flatMap (·.sites)
  unless (bytes.zip code).zipIdx.all (fun ((b, c), i) =>
      b == c || sites.any fun p => p ≤ i && i < p + 32) do
    throw "running code differs from its section"
  for i in v.immutables do
    if let first :: rest := i.sites then
      unless rest.all (fun p => byteSlice code p 32 == byteSlice code first 32) do
        throw s!"the sites of {i.key} differ"

def check (v : ObjectView) (code : Bytes) : Except String Unit := do
  v.validate
  v.attach code

/-- A label of the section: itself, a direct child or a data item. -/
def resolve (v : ObjectView) (label : String) : Except String CodeImage.Extent :=
  match v.data.find? (·.name == label) with
  | some d => pure ⟨d.offset, d.bytes.length⟩
  | none => CodeImage.resolve v.image label

/-- The sites `setimmutable` patches for a key, if the section has a patch table with it. -/
def patchSites (v : ObjectView) (key : String) : Option (List Nat) :=
  (v.patches.find? (·.key == key)).map (·.sites)

/-- The first site of a key in the section, which `loadimmutable` reads. -/
def loadSite (v : ObjectView) (key : String) : Option Nat :=
  (v.immutables.find? (·.key == key)).bind (·.sites.head?)

def libraryAddress (v : ObjectView) (name : String) : Option Word :=
  (v.links.find? (·.name == name)).map (·.address)

/-- `MSTORE(ADD(base, site), value)` at each site in order. A store that faults ends the
sequence with the state the earlier stores reached. -/
def patch (base value : Word) : List Nat → State → Result
  | [], s => .next none s
  | p :: ps, s =>
    match mstore (base + Word.ofNatModulo p) value s with
    | .next _ t => patch base value ps t
    | other => other

end ObjectView

/-- A labelled builtin, with its label apart and its other operands as words in source order:
`setimmutable` takes its base and value, the other four none. It reads the frame's view only
after checking it against the running code. -/
def Opcode.runSymbol (op : Opcode) (label : String) (args : List Word) (s : State) : Result :=
  match s.objectView? with
  | none => .refused op .objectLayoutUnavailable
  | some v =>
    match v.check s.call.code with
    | .error why => .refused op (.objectViewRejected why)
    | .ok () =>
      match op, args with
      | .datasize, [] => match v.resolve label with
        | .ok e => .next (some (Word.ofNatModulo e.size)) s
        | .error _ => .refused op (.unknownObject label)
      | .dataoffset, [] => match v.resolve label with
        | .ok e => .next (some (Word.ofNatModulo e.offset)) s
        | .error _ => .refused op (.unknownObject label)
      | .setimmutable, [base, value] => match v.patchSites label with
        | some sites => ObjectView.patch base value sites s
        | none => .refused op (.unknownImmutable label)
      | .loadimmutable, [] => match v.loadSite label with
        | some p => .next (some (wordOfBytes (byteSlice s.call.code p 32))) s
        | none => .refused op (.unknownImmutable label)
      | .linkersymbol, [] => match v.libraryAddress label with
        | some a => .next (some a) s
        | none => .refused op (.unboundLibrary label)
      | _, _ => .refused op (.wrongArity op.arity (args.length + 1))

end Solcore.Evm
