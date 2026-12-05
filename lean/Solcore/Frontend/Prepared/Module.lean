import Solcore.Frontend.Prepared.Declaration

/-! Prepare declaration heads before resolving the bodies that use them. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

inductive Error where
  | recovery (span : SourceSpan)
  | duplicateGeneratedType (name : String) (generated written : SourceSpan)
  | duplicateConstructor (span : SourceSpan)
  | duplicateFallback (span : SourceSpan)
  | fallbackParameters (span : SourceSpan)
  | mainParameters (span : SourceSpan)
  /-- Preparation stops here until the source-language decisions are made. -/
  | fieldInitializer (span : SourceSpan)
  | runtimeMain (span : SourceSpan)
  deriving Repr, DecidableEq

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
  members : Array Declaration := #[]
  types : Array TypeExpr := #[]
  methods : Array MethodRow := #[]
  fallback : Option (Anchor × FallbackDecl) := none
  ctor : Option (Anchor × ConstructorDecl) := none

private def contractRows (index : Nat) (c : ContractDecl) :
    Except Error (List Declaration × List Declaration) := do
  let contract := c.value.name.value
  let mut rows : ContractRows := {}
  for (m, i) in c.value.members.zipIdx do
    let a : Anchor := ⟨index, some i⟩
    let memberRow := fun name head => row a none m.span [contract, name] head
    match m.value with
    | .error => throw (.recovery m.span)
    | .field f =>
      if let some init := f.value.initializer then throw (.fieldInitializer init.span)
      let name := f.value.name.value
      let sig := signature f.span (name ++ ".ref") [] [named f.span "storage" [f.value.type]]
      let d := row a (some .fieldRef) f.span [contract, name, "ref"]
        (.function sig (.fieldRef ⟨f, rows.types.toList⟩))
      rows := { rows with fields := rows.fields.push d, types := rows.types.push f.value.type }
    | .function f =>
      let sig := f.value.signature
      let name := sig.name.value
      if name == "main" then
        if sig.parameters.elements.isEmpty then throw (.runtimeMain sig.span)
        else throw (.mainParameters sig.span)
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
    (signature cspan "$solcore$constructor$init_" params) (.initializer ctor)
  let copyName := "$solcore$constructor$copy_arguments_for_constructor"
  let copy := helper ctorAnchor .copyArguments cspan copyName
    (signature cspan copyName [] [argumentProduct cspan argTypes]) (.copyArguments ctor)
  let deployName := "$solcore$constructor$start"
  let deploy := helper ctorAnchor .deployment cspan deployName (signature cspan deployName [])
    (.deployment init.origin.key copy.origin.key ((ctor.bind (·.value.payableMarker)).isSome))
  let runtimeName := "$solcore$dispatch$main"
  let s := c.value.name.span
  let runtime := helper owner .runtime s runtimeName (signature s runtimeName [])
    (.runtime ⟨rows.methods.toList, rows.fallback⟩)
  return (rows.preamble.toList, rows.fields.toList ++ rows.members.toList ++ [init, copy, deploy, runtime])

/-- Opt-in preparation. No source text is rewritten or reparsed. -/
def prepareModule (written : ProgramModule) : Except Error Module := do
  let mut preamble := #[]
  let mut items := #[]
  for (item, i) in written.source.items.zipIdx do
    let a : Anchor := ⟨i, none⟩
    let ordinary := fun name => row a none item.span name (.source item)
    match item.value with
    | .error => throw (.recovery item.span)
    | .contract c =>
      let (before, inside) ← contractRows i c
      preamble := preamble ++ before.toArray
      items := (items.push (ordinary [c.value.name.value])) ++ inside.toArray
    | .function f =>
      let sig := f.value.signature
      items := items.push (row a none f.span [sig.name.value]
        (.function sig (.written f.value.body f.value.comptimeLets)))
    | .typeAlias t => items := items.push (ordinary [t.value.name.value])
    | .enum e => items := items.push (ordinary [e.value.name.value])
    | .trait t => items := items.push (ordinary [t.value.name.value])
    | .impl _ => items := items.push (ordinary [])
    | .importDecl _ | .exportDecl _ | .pragmaDecl _ => pure ()
  for phantom in preamble do
    if let .nameType := phantom.head then
      if let some other := items.find? (fun d => d.path == phantom.path && (match d.head with
          | .source item => match item.value with
            | .enum _ | .typeAlias _ | .contract _ | .trait _ => true
            | _ => false
          | _ => false)) then
        throw (.duplicateGeneratedType (String.intercalate "." phantom.path)
          phantom.origin.span other.origin.span)
  return ⟨written, (preamble ++ items).toList⟩

end Solcore.Frontend.Prepared
