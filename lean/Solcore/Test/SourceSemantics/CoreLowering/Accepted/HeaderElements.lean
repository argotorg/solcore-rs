import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Fixture

/-!
# Writes to one element in a `for` header: the header shape and its coverage

`headed` writes elements of a local array in both headers of a `for` loop that never iterates: `a[0] = value`
and `a[1] ~=` before the loop, and `a[2] += value` after each iteration. `counted`'s headers declare and assign a
local.

Runtime checks recognize the `for` headers of both compiled rows on each row's Source: `headed`'s are header
vectors of `ElementItemsShape` (`elementItemsWith?`) and not of `ItemsShape` (`itemsWith?`), and `counted`'s are
of both, its vectors of `ItemsShape` being ones of `ElementItemsShape` (`ItemsShape.elements`). A recognized
vector covers every refined compiler tree of its header at that Source with its writes to one element
(`element_items_covered`), the coverage that `post_correct_elements` and `initial_correct_elements` take. No root
reaches such a header yet, so no flow runs here.

Main declarations: `Tests.SourceCoreAcceptedHeaderElements.HeaderShape` and the runtime check
`Tests.SourceCoreAcceptedHeaderElements.run`.
-/

section
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedHeaderElements
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (compileFixture)
open CellAwareInvocationAcceptedBodyShape (ElementItemsShape elementItemsWith? itemsWith?)

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc", externalLibraries := []
  mainSources := [{path := "main.solc", content := String.intercalate "\n" [
    "pragma solcore;",
    "function headed(value: word) returns (word) { let a: word[] = [value, value, value]; " ++
      "for (a[0] = value, a[1] ~=; false; a[2] += value) { } return a[0]; }",
    "function counted(value: word) returns (word) { for (let go: bool = true; go; go = false) { continue; } " ++
      "return value; }" ]}] }

def options : SourceCoreCompiler.Options :=
  {checkingFuel := 1000, compilationFuel := 1000, specializationBudget := 128}

/-- The trivial expression check. -/
def admitted (id : ExpressionId) : Option (PLift ((fun _ => True) id)) := some ⟨trivial⟩

/-- A `for` header vector of a row's Source of `ElementItemsShape`, and its coverage: every refined compiler tree
of the vector at that Source is covered with its writes to one element. -/
structure HeaderShape (source : TypedSource) (items : List ForItemForm) : Type where
  shape : ElementItemsShape source (fun _ => True) items
  covered : ∀ {policy : SourceCoreLoops.Policy} {site : SourceCoreElaboration.ErrorSite} {result : Core.Ty}
    {reasonAt : ExpressionId → Core.Word} {next : SourceCoreLocalCell.Scope → Except SourceCoreBasic.Error Core.Expr}
    {finalScope : SourceCoreLocalCell.Scope} {finish : Core.Expr} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
    {code : Core.Expr}
    (tree : AcceptedNamedBodyFlow.Items policy source site result reasonAt next finalScope finish fuel scope items
      code),
    tree.Ready → CellAwareInvocationAcceptedForItems.ItemsElementCovered source tree

/-- The `for` headers of a Source, initializer and update, in node order. -/
def headers (source : TypedSource) : List (List ForItemForm × List ForItemForm) :=
  source.nodes.filterMap fun
    | .statement node =>
      match node.form with
      | .forLoop initializer _ post _ => some (initializer, post)
      | _ => none
    | .expression _ => none

/-- A header vector of `ElementItemsShape`, recognized, with its coverage. -/
def observeHeader (source : TypedSource) (items : List ForItemForm) (label : String) :
    IO (HeaderShape source items) :=
  match elementItemsWith? source (fun _ => True) admitted items with
  | some ⟨shape⟩ => pure ⟨shape, fun tree ready =>
      CellAwareInvocationAcceptedBodyShape.element_items_covered rfl tree ready shape⟩
  | none => throw (IO.userError s!"accepted header elements: {label} outside ElementItemsShape")

/-- A header vector of `ItemsShape`, recognized, as one of `ElementItemsShape`, with its coverage. -/
def observePlainHeader (source : TypedSource) (items : List ForItemForm) (label : String) :
    IO (HeaderShape source items) :=
  match itemsWith? source (fun _ => True) admitted items with
  | some ⟨shape⟩ => pure ⟨shape.elements, fun tree ready =>
      CellAwareInvocationAcceptedBodyShape.element_items_covered rfl tree ready shape.elements⟩
  | none => throw (IO.userError s!"accepted header elements: {label} outside ItemsShape")

/-- The row of a compiled program's function of a name. -/
def row (compiled : SourceCoreUnifiedCompilation.Compiled) (name : String) :
    IO SourceCoreGeneralFunctions.Function :=
  match compiled.indexed.base.functions.find? (fun named =>
      (compiled.sourceProgram.signatures.functions.find? fun signature =>
        decide (named.specialized.function.typedBody.owner = signature.id)).any (·.name == name)) with
  | some named => pure named
  | none => throw (IO.userError s!"accepted header elements: no row {name}")

/-- The headers of `headed` and of `counted`, recognized on their rows' Sources. -/
def run : IO Unit := do
  let fixture ← compileFixture workspace options
  let headed := CallableIndexedNamedGeneration.source (← row fixture.recipe.compiled "headed")
  let counted := CallableIndexedNamedGeneration.source (← row fixture.recipe.compiled "counted")
  let [(initializer, post)] := headers headed
    | throw (IO.userError "accepted header elements: headed's for header")
  let [(plainInitializer, plainPost)] := headers counted
    | throw (IO.userError "accepted header elements: counted's for header")
  let _initial ← observeHeader headed initializer "headed's initializer"
  let _update ← observeHeader headed post "headed's update"
  unless (itemsWith? headed (fun _ => True) admitted initializer).isNone &&
      (itemsWith? headed (fun _ => True) admitted post).isNone do
    throw (IO.userError "accepted header elements: headed's headers are of ItemsShape")
  let _plainInitial ← observePlainHeader counted plainInitializer "counted's initializer"
  let _plainUpdate ← observePlainHeader counted plainPost "counted's update"
  unless (elementItemsWith? counted (fun _ => True) admitted plainInitializer).isSome &&
      (elementItemsWith? counted (fun _ => True) admitted plainPost).isSome do
    throw (IO.userError "accepted header elements: counted's headers are not of ElementItemsShape")
  IO.println "ACCEPTED_HEADER_ELEMENTS_PASS: headed's for headers, a[0] = value, a[1] ~= and a[2] += value, \
    are of ElementItemsShape and not of ItemsShape, and are covered with their element writes; counted's are of both"

end Tests.SourceCoreAcceptedHeaderElements
end
