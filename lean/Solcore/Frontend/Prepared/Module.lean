import Solcore.Frontend.Prepared.Declaration

/-! Prepare declaration heads before resolving the bodies that use them. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

structure RuntimeConflict where
  memberSpan : SourceSpan
  mainSpan : SourceSpan
  deriving Repr, DecidableEq

inductive Error where
  | recovery (span : SourceSpan)
  | duplicateGeneratedType (name : String) (generated written : SourceSpan)
  | duplicateConstructor (span : SourceSpan)
  | duplicateFallback (span : SourceSpan)
  | fallbackParameters (span : SourceSpan)
  | mainParameters (span : SourceSpan)
  | mappingInitializer (span : SourceSpan)
  | runtimeMain (conflicts : List RuntimeConflict)
  | multipleRuntimeMains (first second : SourceSpan)
  deriving Repr, DecidableEq

/-- The place checker receives an ordinary assignment in contract scope with
the field reference identified independently of the constructor's binders. -/
structure GeneratedAssignment where
  originName : String
  field : Anchor
  scope : Key
  target : Key
  statement : Statement
  deriving Repr

/-- Materialize after resolving the field type, so aliases of mappings get the
same diagnostic. The full-source resolver supplies std's nominal mapping ID. -/
def FieldAssignment.assignment (a : FieldAssignment) (resolved : TypeSystem.Ty)
    (stdMapping : Option Resolved.DeclarationId) : Except Error GeneratedAssignment := do
  let mapping := match resolved with
    | .mapping .. => true
    | .application (.application (.constructor (.declaration id)) _) _ => stdMapping == some id
    | _ => false
  if mapping then throw (.mappingInitializer a.value.span)
  let span := SourceSpan.cover a.name.span a.value.span
  return ⟨"ContractFieldInitializer", a.field, a.scope, a.target, ⟨span,
    .assignValue ⟨a.name.span, .identifier a.name⟩ ⟨a.value.span, .equal⟩ a.value⟩⟩

def dispatchName (contract methodName : String) : String :=
  let name := "DispatchNameTy_" ++ contract ++ "_" ++ methodName
  if contract.contains '_' || methodName.contains '_' then
    name ++ "__" ++ toString contract.utf8ByteSize ++ "_" ++ toString methodName.utf8ByteSize
  else name

private def named (s : SourceSpan) (name : String) (args : List TypeExpr := []) : TypeExpr :=
  ⟨s, .named ⟨s, ⟨⟨⟨s, name⟩, []⟩⟩⟩ (match args with
    | [] => none
    | a :: tail => some ⟨s, ⟨a, tail⟩⟩)⟩

private def argumentProduct (s : SourceSpan) : List TypeExpr → TypeExpr
  | [] => ⟨s, .tuple []⟩
  | [arg] => arg
  | first :: second :: rest => ⟨s, .tuple [first, argumentProduct s (second :: rest)]⟩

private def signature (s : SourceSpan) (name : String) (params : List FunctionParameter)
    (result : List TypeExpr := []) : FunctionSignature :=
  ⟨s, ⟨s, name⟩, none, ⟨s, params⟩, ⟨none, none⟩, some ⟨s, ⟨s, result⟩⟩, none⟩

private def row (anchor : Anchor) (kind : Option GeneratedKind) (span : SourceSpan)
    (path : List String) (head : Head) : Declaration :=
  ⟨path, ⟨⟨anchor, kind⟩, span⟩, head⟩

private def methodNameHeads (contract : String) (a : Anchor) (sig : FunctionSignature) :
    List Declaration := Id.run do
  let s := sig.span
  let methodName := sig.name.value
  let name := dispatchName contract methodName
  let implName := "impl#SigString<" ++ name ++ ">"
  let param := ⟨s, .typed none ⟨s, "p"⟩ (named s "Proxy" [named s name])⟩
  return [
    row a (some .dispatchName) s [name] .nameType,
    row a (some .sigStringImpl) s [implName] (.sigStringImpl ⟨a, some .dispatchName⟩ ⟨a, some .sigStringMethod⟩),
    row a (some .sigStringMethod) s [implName, "sigStr"]
      (.function (signature s "sigStr" [param] [named s "string"]) (.sigString methodName))]

private structure ContractRows where
  preamble : Array Declaration := #[]
  fields : Array Declaration := #[]
  assignments : Array FieldAssignment := #[]
  members : Array Declaration := #[]
  types : Array TypeExpr := #[]
  methods : Array MethodRow := #[]
  fallback : Option (Anchor × FallbackDecl) := none
  ctor : Option (Anchor × ConstructorDecl) := none
  main : Option (Key × SourceSpan) := none

/-- Find both locations even when the public surface precedes main. Report
each unreachable member, in source order, across the whole module. -/
private def runtimeConflicts (item : TopItem) : List RuntimeConflict := Id.run do
  let .contract c := item.value | return []
  let some mainSpan := c.value.members.findSome? (fun m => match m.value with
    | .function f =>
      let sig := f.value.signature
      if sig.name.value == "main" && sig.parameters.elements.isEmpty then some sig.name.span else none
    | _ => none) | return []
  return c.value.members.filterMap fun m => match m.value with
    | .function f =>
      let sig := f.value.signature
      if sig.name.value != "main" && sig.modifiers.publicMarker.isSome then
        some ⟨sig.name.span, mainSpan⟩ else none
    | .fallback f => some ⟨f.span, mainSpan⟩
    | _ => none

private def contractRows (index : Nat) (c : ContractDecl) :
    Except Error (List Declaration × Key × List Declaration) := do
  let contract := c.value.name.value
  let mut rows : ContractRows := {}
  for (m, i) in c.value.members.zipIdx do
    let a : Anchor := ⟨index, some i⟩
    let memberRow := fun name head => row a none m.span [contract, name] head
    match m.value with
    | .error => throw (.recovery m.span)
    | .field f =>
      if let some init := f.value.initializer then
        if let .mapping .. := f.value.type.value then throw (.mappingInitializer init.span)
        rows := { rows with assignments := rows.assignments.push ⟨a, f.value.name, init⟩ }
      let name := f.value.name.value
      let sig := signature f.span (name ++ ".ref") [] [named f.span "storage" [f.value.type]]
      let d := row a (some .fieldRef) f.span [contract, name, "ref"]
        (.function sig (.fieldRef ⟨f, rows.types.toList⟩))
      rows := { rows with fields := rows.fields.push d, types := rows.types.push f.value.type }
    | .function f =>
      let sig := f.value.signature
      let name := sig.name.value
      if name == "main" then
        unless sig.parameters.elements.isEmpty do throw (.mainParameters sig.parameters.span)
        if let some (_, first) := rows.main then throw (.multipleRuntimeMains first sig.name.span)
        rows := { rows with main := some (⟨a, none⟩, sig.name.span) }
      let d := memberRow name (.function sig (.written f.value.body f.value.comptimeLets))
      rows := { rows with members := rows.members.push d }
      if sig.modifiers.publicMarker.isSome && name != "fallback" then
        let first := rows.methods.find? (·.signature.name.value == name)
        if first.isNone then
          rows := { rows with preamble := rows.preamble ++ (methodNameHeads contract a sig).toArray }
        let key := first.map (·.nameType) |>.getD ⟨a, some .dispatchName⟩
        rows := { rows with methods := rows.methods.push ⟨a, sig, key⟩ }
    | .fallback f =>
      if rows.fallback.isSome then throw (.duplicateFallback f.span)
      unless f.value.parameters.elements.isEmpty do throw (.fallbackParameters f.span)
      let sig := signature f.span "fallback" []
      let d := memberRow "fallback" (.function sig (.written f.value.body []))
      rows := { rows with members := rows.members.push d, fallback := some (a, f) }
    | .constructor f =>
      if rows.ctor.isSome then throw (.duplicateConstructor f.span)
      rows := { rows with ctor := some (a, f) }
    | .enum e =>
      rows := { rows with members := rows.members.push (memberRow e.value.name.value (.localData e)) }
    | .typeAlias t =>
      rows := { rows with members := rows.members.push (memberRow t.value.name.value (.localAlias t)) }
  let owner : Anchor := ⟨index, none⟩
  let ctor := rows.ctor.map Prod.snd
  let ctorAnchor := (rows.ctor.map Prod.fst).getD owner
  let cspan := (ctor.map (·.span)).getD c.value.name.span
  let params := (ctor.map (·.value.parameters.elements)).getD []
  let argTypes ← params.mapM fun param => match param.value with
    | .typed _ _ t => pure t
    | .error => throw (.recovery param.span)
  let helper := fun a kind span name sig body =>
    row a (some kind) span [contract, name] (.function sig body)
  let init := helper ctorAnchor .constructorInit cspan "constructor"
    (signature cspan "$solcore$constructor$init_" params) (.initializer ⟨rows.assignments.toList, ctor⟩)
  let copyName := "$solcore$constructor$copy_arguments_for_constructor"
  let copy := helper ctorAnchor .copyArguments cspan copyName
    (signature cspan copyName [] [argumentProduct cspan argTypes]) (.copyArguments ctor)
  let deployName := "$solcore$constructor$start"
  let deploy := helper ctorAnchor .deployment cspan deployName (signature cspan deployName [])
    (.deployment init.origin.key copy.origin.key ((ctor.bind (·.value.payableMarker)).isSome))
  let inside := rows.fields.toList ++ rows.members.toList ++ [init, copy, deploy]
  if let some (main, _) := rows.main then return ([], main, inside)
  let runtimeName := "$solcore$dispatch$main"
  let s := c.value.name.span
  let runtime := helper owner .runtime s runtimeName (signature s runtimeName [])
    (.runtime ⟨rows.methods.toList, rows.fallback⟩)
  return (rows.preamble.toList, runtime.origin.key, inside ++ [runtime])

/-- Opt-in preparation. No source text is rewritten or reparsed. -/
def prepareModule (written : ProgramModule) : Except Error Module := do
  let conflicts := written.source.items.flatMap runtimeConflicts
  unless conflicts.isEmpty do throw (.runtimeMain conflicts)
  let mut preamble := #[]
  let mut items := #[]
  for (item, i) in written.source.items.zipIdx do
    let a : Anchor := ⟨i, none⟩
    let ordinary := fun name => row a none item.span name (.source item)
    match item.value with
    | .error => throw (.recovery item.span)
    | .contract c =>
      let (before, runtime, inside) ← contractRows i c
      preamble := preamble ++ before.toArray
      items := (items.push (row a none item.span [c.value.name.value] (.contract c runtime))) ++ inside.toArray
    | .function f =>
      let sig := f.value.signature
      items := items.push (row a none f.span [sig.name.value]
        (.function sig (.written f.value.body f.value.comptimeLets)))
    | .typeAlias t => items := items.push (ordinary [t.value.name.value])
    | .enum e => items := items.push (ordinary [e.value.name.value])
    | .trait t => items := items.push (ordinary [t.value.name.value])
    | .impl _ => items := items.push (ordinary [])
    | .importDecl _ | .exportDecl _ | .pragmaDecl _ => pure ()
  -- A dispatch name is reserved in the whole module, as the compiler reserves it: a contract,
  -- type, alias or trait of that name collides, and so does a contract-local type or alias,
  -- whose path is qualified by its contract. The written name's span is reported.
  for phantom in preamble do
    if let .nameType := phantom.head then
      let some name := phantom.path.getLast? | continue
      if let some span := items.findSome? (fun d => match d.head with
          | .contract c _ => if d.path == [name] then some c.value.name.span else none
          | .source item => if d.path != [name] then none else match item.value with
            | .enum e => some e.value.name.span
            | .typeAlias a => some a.value.name.span
            | .trait t => some t.value.name.span
            | _ => none
          | .localData e => if d.path.getLast? == some name then some e.value.name.span else none
          | .localAlias a => if d.path.getLast? == some name then some a.value.name.span else none
          | _ => none) then
        throw (.duplicateGeneratedType (String.intercalate "." phantom.path) phantom.origin.span span)
  return ⟨written, (preamble ++ items).toList⟩

end Solcore.Frontend.Prepared
