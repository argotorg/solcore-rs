import Solcore.Prove.Load
import Solcore.Prove.Load.Native
import Solcore.Prove.Load.NativeNames
import Solcore.Prove.Load.Method
import Solcore.Frontend.StandardReach
import Solcore.Frontend.StandardSources

/-! Both producers publish through the same registry and lookup interface. -/

namespace Solcore.Prove.Load.Test.Publisher
open Lean Elab Command
open Frontend Frontend.SourceInference SourceSemantics

private def checkSources (entry : String) (files : List Workspace.RawSourceFile) :
    Except String CheckedProgram := do
  let workspace ← (StandardReach.loadProgramWith ⟨entry, files, []⟩ []).mapError reprStr
  (Frontend.checkLoadedProgram workspace).mapError reprStr

/-- The fixture's publication: names from `NativeNames`, origins from the sources, and the
contract table of `lower.sol` written out. No SAIL input is used on this path. -/
private def fixtureInfo (checked : CheckedProgram) (label : String) (module : Workspace.ModuleId)
    (files : List Workspace.RawSourceFile) (base : Option Loaded) : Except String FragmentInfo := do
  let s := checked.signatures
  let imported := Std.HashMap.ofList ((base.map (·.ids)).getD #[]).toList
  let names ← NativeNames.publicNames s fun id => !imported.contains (idPlaceholder id)
  let mut origins := {}
  let mut contracts := #[]
  let digest := fun (text : String) => StandardSources.hex (StandardSources.sha256 text.toUTF8)
  let origin := fun (span : Solcore.Syntax.SourceSpan) (name : String) => do
    let file ← files.find? (·.path == span.source.path)
    return ({ path := file.path, hash := digest file.content, item := name
              generated := none, statementEnds := #[] } : BodyOrigin)
  let nameOf := fun (id : Resolved.DeclarationId) =>
    (names.declarations.find? (·.2.2 == id)).map (·.1)
  for f in s.functions do
    if let some name := nameOf f.id then
      if let some o := origin f.source.span f.name then origins := origins.insert name o
  for c in s.contracts do
    let some name := nameOf c.id | continue
    let function (n : String) : Except String Resolved.DeclarationId := do
      let some f := s.functions.find? (·.name == n) | throw s!"missing fixture function {n}"
      return f.id
    let methods := [⟨"mint", ← function "mint", "0xa0712d68", "mint(uint256)", false⟩,
                    ⟨"run", ← function "run", "0xc0406226", "run()", false⟩]
    let fields := [⟨"supply", .word, ← function "supplyRef"⟩]
    contracts := contracts.push { id := c.id, name, fields, constructor := none
                                  deploy := ← function "deployShell", runtime := some (← function "callbacks")
                                  methods, fallback := none, sourceFunctions := methods.map fun m => (m.name, m.function) }
  for impl in s.implementations do
    for m in impl.methods do
      let some (name, _) := names.methods.find? (·.2 == m.id) | continue
      if let some o := origin m.source.span name then origins := origins.insert name o
  let hash := digest (toJson (files.map fun f => (f.path, f.content))).compress
  return { identity := ⟨label, hash⟩, dependency := base.map (·.library.identity)
           module, names, origins, contracts }

-- Each source tree is read independently, as a declared Lean input of this fixture.
private def lowerFiles : List Workspace.RawSourceFile :=
  [⟨"lower.sol", include_str "fixtures/publisher/lower.sol"⟩]
private def mainFiles : List Workspace.RawSourceFile :=
  [⟨"main.sol", include_str "fixtures/publisher/main.sol"⟩,
   ⟨"left.sol", include_str "fixtures/publisher/left.sol"⟩,
   ⟨"right.sol", include_str "fixtures/publisher/right.sol"⟩]
private def shapeFiles : List Workspace.RawSourceFile :=
  [⟨"shapes.sol", include_str "fixtures/publisher/shapes.sol"⟩,
   ⟨"maptype.sol", include_str "fixtures/publisher/maptype.sol"⟩]

private def publishFixture (ns : Name) (file : String) (parent : Option Name := none) : CommandElabM Unit := do
  let (entry, files) ← match file with
    | "lower" => pure ("lower.sol", lowerFiles)
    | "main" => pure ("main.sol", mainFiles)
    | "shapes" => pure ("shapes.sol", shapeFiles)
    | "joined" => pure ("joined.sol",
        ⟨"joined.sol", include_str "fixtures/publisher/joined.sol"⟩ :: mainFiles)
    | _ => throwError "unknown fixture"
  let current ← getCurrNamespace
  let base ← parent.mapM fun id => do
    let some lib := (libraries.getState (← getEnv)).find? (·.namespaceName == current ++ id)
      | throwError "unknown prefix"
    pure lib
  let checked ← ofExcept (checkSources entry files)
  let some segment := Workspace.PathSegment.parse file | throwError "invalid fixture path"
  let path : Workspace.ModulePath := ⟨[segment], by simp⟩
  let info ← ofExcept (fixtureInfo checked file ⟨.main, path⟩ files base)
  publishChecked (mkIdent ns) info checked base

run_cmd publishFixture `Lower "lower"
run_cmd publishFixture `Native "main" (some `Lower)
run_cmd publishFixture `Shapes "shapes" (some `Native)
run_cmd publishFixture `Joined "joined" (some `Shapes)

-- A control for the same library can be loaded after its native publication.
solcore_load Control from "fixtures/publisher/main.sail.json"
  hash "1965d9220057ca5c0b60fd56cd6f52a408b4176a5dde682041c3d4806aa0b305"
solcore_certify Control

-- The native names of `main.sol` are the compiler's: the control's document has the same
-- declarations, kinds and methods.
run_cmd do
  let ns ← getCurrNamespace
  let entries := libraries.getState (← getEnv)
  let some native := entries.find? (·.namespaceName == ns ++ `Native) | throwError "missing Native"
  let some control := entries.find? (·.namespaceName == ns ++ `Control) | throwError "missing Control"
  let names (l : Loaded) : Array String :=
    ((l.library.ids.map fun ((n, k, _) : String × Kind × Resolved.DeclarationId) => s!"{k.word} {n}") ++
      l.library.methodFunctions.map fun ((n, _, _) : String × String × Nat) => s!"method {n}").qsort (· < ·)
  unless names native == names control do
    throwError "native names {names native} differ from the compiler's {names control}"

/-- info: nothing is left out -/
#guard_msgs in #solcore_left_out Native

/-- info: Solcore.Prove.Load.Test.Publisher.Native passes fault admission -/
#guard_msgs in #solcore_admission Native

example : Determinism.FaultCatalog Control.program := Control.faultCatalog
example : Determinism.FaultCatalog Native.program := Native.faultCatalog
example : Lower.program.Extends Native.program := Native.extends
example : Native.program.Extends Shapes.program := Shapes.extends

example : Native.left.same.id.declarationIndex = 2 ∧ Native.right.same.id.declarationIndex = 2 :=
  ⟨rfl, rfl⟩
example : Native.left.same.id ≠ Native.right.same.id := by decide
example : isIdPlaceholder (idPlaceholder Native.left.same.id) = true := rfl
example : isIdPlaceholder `_solcore_id.left.same.id = false := rfl
example : Native.left.same.id.moduleId.path.render = "left" := rfl
example : Native.right.same.id.moduleId.path.render = "right" := rfl
example : Native.program.functions.find? (fun d => decide (d.body.owner = Native.left.same.id)) =
    some Native.left.same.definition :=
  Native.sorted.definition?_extend Native.apart (index := solcore_position% Native.left.same.definition) rfl
example : Native.program.functions.find? (fun d => decide (d.body.owner = Native.right.same.id)) =
    some Native.right.same.definition :=
  Native.sorted.definition?_extend Native.apart (index := solcore_position% Native.right.same.definition) rfl
example : Native.program.signatures.contracts[0]? = some Lower.lower.Shell.signature := rfl
example {p : Program} (ext : Lower.program.Extends p) :
    p.signatures.contract? Lower.lower.Shell.id = some Lower.lower.Shell.signature :=
  ext.contract? (Lower.sorted.contract? (index := solcore_position% Lower.lower.Shell.signature) rfl)
example : Lower.lower.Shell.signature.source.value.name.value = "Shell" := rfl
example : Lower.contracts = [Lower.lower.Shell.contract] := rfl
example : Lower.lower.Shell.contract.deploy = Lower.lower.deployShell.id := rfl
example : Lower.lower.Shell.contract.fieldIndex? "supply" = some 0 := rfl
example : Lower.lower.Shell.contract.fields = [⟨"supply", .word, Lower.lower.supplyRef.id⟩] := rfl
example : Native.left.same.signature.source.value.signature.name.value = "same" := rfl

private def callees (s : TypedSource) := s.nodes.filterMap fun
  | .expression {form := .reference _ (.declaration f), ..} => some f.declaration
  | _ => none

-- The surface proof reads the literal table, including first-class callback references.
example : Lower.lower.Shell.contract.runtime = some Lower.lower.callbacks.id := rfl
example : callees Lower.lower.callbacks.source =
    Lower.lower.Shell.contract.methods.map (·.function) ++ [Lower.lower.defaultFallback.id] := rfl

example : callees Native.main.top.source = [Native.right.same.id, Native.left.same.id] := rfl
example : callees Joined.joined.usePrevious.source = [Native.left.same.id] := rfl
example : Joined.own.signatures.functions = [Joined.joined.usePrevious.signature] := rfl
example : Determinism.FaultCatalog Joined.program := Joined.faultCatalog
example : callees Control.main.top.source = [Control.right.same.id, Control.left.same.id] := rfl
example : Numbered Native.main.top.requirements Native.main.top.source := Native.main.top.numbered
example : Numbered Control.main.top.requirements Control.main.top.source := Control.main.top.numbered

example : Native.main.«impl#Size<word>».size.definition.headerRecipe = .primarySuffix := rfl
example : Control.main.«impl#Size<word>».size.definition.headerRecipe = .primarySuffix := rfl

example {p : Program} (ext : Native.program.Extends p) :
    Eval.methodEntry? p Native.main.«impl#Size<word>».signature.head Native.main.«impl#Size<word>».id "size" =
      some ⟨Native.main.«impl#Size<word>».signature, Native.main.Size.signature,
        Native.main.«impl#Size<word>».size.signature, Native.main.«impl#Size<word>».size.definition⟩ :=
  MethodIndex.methodEntry?_of_extends (i := solcore_method_index% Native.main.«impl#Size<word>».size.definition)
    ext Native.distinct rfl

-- These are the literal, binder and ledger equations the mapping law reduces.
private def returnsOne (owner : Resolved.DeclarationId) : List Node :=
  let root : StatementId := ⟨⟨owner, 0⟩⟩
  let lit : ExpressionId := ⟨⟨owner, 1⟩⟩
  [.statement ⟨root, emptySpan, .word, .returnStmt (some lit)⟩,
   .expression ⟨lit, emptySpan, .word, .integerLiteral (.decimal "1") ⟨1, .word, ⟨0⟩, none⟩, [⟨0⟩], [], none⟩]

example : Native.main.«impl#Size<word>».size.source.nodes = returnsOne Native.main.«impl#Size<word>».id := rfl
example : Control.main.«impl#Size<word>».size.source.nodes = returnsOne Control.main.«impl#Size<word>».id := rfl

-- Numbering uses the occurrence forest and the ledger owner even when neither
-- original ID coincides with its position.
run_cmd
  let checked ← ofExcept (checkSources "main.sol" mainFiles)
  let [m] := (Program.ofChecked checked).methods | throwError "missing Size method"
  let b := m.body
  let [row] := b.solvedRequirements | throwError "missing literal evidence"
  let root : StatementId := ⟨⟨b.owner, 8⟩⟩
  let lit : ExpressionId := ⟨⟨b.owner, 19⟩⟩
  let q : RequirementId := ⟨17⟩
  let source := { b.source with roots := [.statement root], nodes := [
    .expression ⟨lit, emptySpan, .word, .integerLiteral (.hexadecimal "0x1") ⟨1, .word, q, none⟩, [q], [], none⟩,
    .statement ⟨root, emptySpan, .word, .returnStmt (some lit)⟩] }
  let original := { b with source, solvedRequirements := [{row with id := q}] }
  let c ← ofExcept (canonicalBody (fun _ => none) original)
  unless c.body.source.nodes == returnsOne b.owner && c.body.solvedRequirements == [row] &&
      c.positions.requirements == #[q] do throwError "incorrect occurrence or requirement renaming"

-- The existing frontend profile retains its structural mapping spelling.
example : Shapes.shapes.mappingSugar.signature.returnTypes =
    [.mapping (.parameter ⟨Shapes.shapes.mappingSugar.id, 0⟩) (.parameter ⟨Shapes.shapes.mappingSugar.id, 1⟩)] := rfl

private def patternSources (s : TypedSource) := s.nodes.flatMap fun
  | .statement { form := .matchWith m, .. } => m.cases.map (·.pattern.source)
  | _ => []

-- A qualified or parenthesized pattern publishes the reader's source, as a document gives it.
example : patternSources Shapes.shapes.qualifiedWord.source =
    [.constructor emptySpan none [] "storage" 1] := rfl
example : patternSources Shapes.shapes.groupedWord.source =
    [.constructor emptySpan none [] "storage" 1] := rfl

local notation "sizeImpl" => Shapes.shapes.«impl#StorageSize<mapping($0,$1)>».id
local notation "sizeSource" => Shapes.shapes.«impl#StorageSize<mapping($0,$1)>».size.source

example : (sizeSource).nodes = returnsOne sizeImpl := rfl
example : (sizeSource).inputs =
    [⟨⟨sizeImpl, 0⟩, "x", .mono (.nominal Shapes.shapes.Proxy.id
      [.nominal Shapes.maptype.mapping.id [.parameter ⟨sizeImpl, 0⟩, .parameter ⟨sizeImpl, 1⟩]]), [], false, none, false⟩] := rfl
example : Shapes.shapes.«impl#StorageSize<mapping($0,$1)>».size.requirements =
    [⟨⟨0⟩, ProgramSignatures.builtinIntPredicate .word,
      .implementation (.byImpl (ProgramSignatures.builtinIntPredicate .word) (.builtin .intWord) [])⟩] := rfl

-- Pattern rows are allocated immediately before their arm. Hexadecimal input and
-- the document's decimal spelling have the same public literal and evidence order.
private def armRows (s : TypedSource) : List Nat × List (Syntax.CoreLiteralValue × Nat) :=
  let patterns := s.nodes.flatMap fun
    | .statement {form := .matchWith m, ..} => m.requirements.map (·.index)
    | _ => []
  let literals := s.nodes.filterMap fun
    | .expression {form := .integerLiteral lit r, ..} => some (lit, r.requirement.index)
    | _ => none
  (patterns, literals)

example : armRows Control.main.literalArms.source =
    ([0, 2], [(.decimal "11", 1), (.decimal "17", 3), (.decimal "7", 4)]) := rfl
example : armRows Native.main.literalArms.source = armRows Control.main.literalArms.source := rfl

-- The storage match puts its visible payload before its hidden scrutinee.
local notation "repImpl" => Shapes.shapes.«impl#Typedef<storage($0),word>».id
local notation "repSource" => Shapes.shapes.«impl#Typedef<storage($0),word>».rep.source
example : ((repSource).nodes.filterMap fun
    | .statement {form := .matchWith m, ..} => some (m.hiddenScrutinee, m.cases.flatMap (·.pattern.binderIds))
    | _ => none) = [(⟨repImpl, 2⟩, [⟨repImpl, 1⟩])] := rfl
example : (repSource).lookupExpression? ⟨⟨repImpl, 3⟩⟩ =
    some { id := ⟨⟨repImpl, 3⟩⟩, span := emptySpan, type := .word,
           form := .reference "w" (.local ⟨repImpl, 1⟩) } := rfl

example : Native.own.signatures.resolutionRules.length < Shapes.program.signatures.resolutionRules.length := by decide
example : (Shapes.program.methods[0]?).map (·.headerRecipe) = some .primarySuffix := rfl

run_cmd
  let doc ← ofExcept (Json.parse (include_str "fixtures/publisher/main.sail.json"))
  let sources ← ofExcept (doc.getObjValAs? (List Json) "sources")
  let pins : List (String × String) ← sources.mapM fun (src : Json) => do
    return (← Lean.ofExcept (src.getObjValAs? String "path"), ← Lean.ofExcept (src.getObjValAs? String "hash"))
  let expected := mainFiles.map fun f => (f.path, StandardSources.hex (StandardSources.sha256 f.content.toUTF8))
  unless pins.length == expected.length && expected.all pins.contains do
    throwError "SAIL control and native fixture sources differ"
  let loaded := libraries.getState (← getEnv)
  let current ← getCurrNamespace
  let get := fun (n : Name) => loaded.find? (·.namespaceName == current ++ n)
  let some native := get `Native | throwError "missing native publication"
  let some control := get `Control | throwError "missing SAIL control"
  let names := fun (lib : Loaded) => (lib.library.ids.map (·.1) ++ lib.methods).toList.mergeSort
  unless names native == names control do throwError "public names differ"
  unless native.library.leftOut.isEmpty && control.library.leftOut.isEmpty do throwError "omitted fixture body"
  let some source := native.positions["main:main.top"]? | throwError "missing original occurrences"
  unless source.nodes.size == 6 && source.nodes.all (fun n =>
      let span := match n with | .statement s => s.span | .expression e => e.span
      span.source.path == "main.sol" && span.startByte < span.endByte) do
    throwError "incomplete original occurrence table"
  let root := (System.FilePath.mk (← getFileName)).parent.getD "." / "fixtures/publisher"
  let location ← admissionLocation native "main:main.top" 2 "" (some root)
  unless location.contains "main.sol:4:" do throwError "unmapped native location {location}"
  unless (← liftTermElabM (nodeTerms (native.namespaceName ++ `main.top.source))).size == 6 do
    throwError "native nodes are not a literal table"

end Solcore.Prove.Load.Test.Publisher
