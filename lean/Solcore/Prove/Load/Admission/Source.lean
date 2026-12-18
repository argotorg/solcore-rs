import Solcore.Prove.Load.Command
import Solcore.Frontend.StandardSources
import Solcore.Syntax.Parser

/-! Map a refused occurrence back to the writer's outer statement in the matching source. -/

namespace Solcore.Prove.Load

open Solcore.Syntax

/-- Candidate source bodies for a qualified SAIL item. Ambiguous impl heads never select
an arbitrary method. Generated helpers can point only to the owning contract. -/
private def sourceBodies (item : String) (parsed : ParsedFile) : List Block :=
  parsed.items.flatMap fun declaration =>
    match declaration.value with
    | .function f => if f.value.signature.name.value == item then [f.value.body] else []
    | .contract c =>
      match item.dropPrefix? (c.value.name.value ++ ".") with
      | none => []
      | some member => c.value.members.filterMap fun m =>
        match m.value with
        | .function f => if f.value.signature.name.value == member then some f.value.body else none
        | .constructor d => if member == "constructor" then some d.value.body else none
        | .fallback d => if member == "fallback" then some d.value.body else none
        | _ => none
    | .impl impl =>
      if item.startsWith ("impl#" ++ impl.value.traitName.value ++ "<") then
        impl.value.methods.filterMap fun m =>
          let f := m.value.declaration
          let suffix := "." ++ f.value.signature.name.value
          if !item.endsWith suffix then none else
          let head := (item.dropEnd suffix.length).toString
          let numbered := match head.splitOn ">#" with
            | [_, digits] => digits.toNat?.any (fun n => n > 0 && toString n == digits)
            | _ => false
          if head.endsWith ">" || numbered then some f.value.body else none
      else []
    | _ => []

private def sourceRange (file : SourceFile) (span : SourceSpan) : String :=
  let map := Lean.FileMap.ofString file.content
  let first := map.toPosition ⟨span.startByte⟩
  let last := map.toPosition ⟨span.endByte⟩
  let start := s!"{file.id.path}:{first.line}:{first.column + 1}"
  if first.line == last.line then start else s!"{start}–{last.line}:{last.column + 1}"

private def statementLocations (origin : BodyOrigin) (statement : Option Nat) (token : String)
    (file : SourceFile) : List String := Id.run do
  let .ok out := Parser.parse file | return []
  if origin.generated.isSome then
    return out.parsed.items.filterMap fun item => do
      let .contract c := item.value | none
      guard (c.value.name.value == origin.item)
      return sourceRange file c.value.name.span
  let some index := statement | return []
  let spans := (sourceBodies origin.item out.parsed).filterMap fun body => do
    guard (body.value.length == origin.statementEnds.size)
    return (← body.value[index]?).span
  return spans.flatMap fun span =>
    let tokens := out.tokens.filter fun t =>
      span.startByte ≤ t.span.startByte && t.span.endByte ≤ span.endByte && t.value.spelling == token
    if tokens.isEmpty then [sourceRange file span] else tokens.map (sourceRange file ·.span)

/-- Verify the source against the writer's SHA-256 before assigning line numbers. -/
private def sourceFile? (roots : List System.FilePath) (origin : BodyOrigin) : IO (Option SourceFile) := do
  let path : System.FilePath := origin.path
  if path.isAbsolute || path.components.contains ".." || path.extension != some "sol" then
    return none
  for root in roots do
    let .ok bytes ← (IO.FS.readBinFile (root / path)).toBaseIO | continue
    if Frontend.StandardSources.hex (Frontend.StandardSources.sha256 bytes) == origin.hash then
      if let some content := String.fromUTF8? bytes then
        return some { id := ⟨.main, origin.path⟩, content }
  return none

def admissionLocation (entry : Loaded) (name : String) (occurrence : Nat) (token : String)
    (sourceRoot : Option System.FilePath) : IO String := do
  let originalSpan := do
    let p ← entry.positions[name]?
    match ← p.nodes[occurrence]? with
    | .statement n => some n.span
    | .expression n => some n.span
  let some origin := entry.library.origins[name]? | return originalSpan.elim "" fun s =>
    s!" ({s.source.path}, bytes {s.startByte}–{s.endByte})"
  let index := origin.statementEnds.findIdx? (occurrence < ·)
  let context := match origin.generated, index with
    | some kind, _ => s!"generated {kind} for {origin.item}"
    | _, some i => s!"source statement {i + 1} of {origin.item}"
    | _, none => s!"source item {origin.item}"
  let roots := sourceRoot.toList ++ entry.documentDir.toList.flatMap fun dir =>
    [dir, dir / "src", dir / "../../.." / "src"]
  if let some file ← sourceFile? roots origin then
    if let some span := originalSpan then
      if span.source.path == origin.path && span.startByte ≤ span.endByte && span.endByte ≤ file.content.utf8ByteSize then
        return s!" ({sourceRange file span}, {context})"
    match statementLocations origin index token file with
    | [range] => return s!" ({range}, {context})"
    | [] => pure ()
    | candidates => return s!" ({context}, candidate locations: {", ".intercalate candidates})"
  return s!" ({origin.path}, {context})"

end Solcore.Prove.Load
