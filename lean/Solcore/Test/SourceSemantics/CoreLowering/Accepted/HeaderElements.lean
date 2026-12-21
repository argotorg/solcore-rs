import Solcore.Test.SourceSemantics.CoreLowering.Accepted.Fixture

/-!
# Writes to one element in a `for` header: the header shape and its coverage

`headed` writes elements of a local array in both headers of a `for` loop that never iterates: `a[0] = value`
and `a[1] ~=` before the loop, and `a[2] += value` after each iteration. `counted`'s headers declare and assign a
local.

Runtime checks recognize the `for` headers of both compiled rows on each row's Source as header vectors of
`ItemsShape` (`itemsWith?`): `headed`'s with their writes to one element, `counted`'s with a declaration and a
bare assignment. A recognized vector covers every refined compiler tree of its header at that Source, its writes
to one element included (`items_covered`), the coverage that `post_correct` and `initial_correct` take. No flow
runs here: `Tests.SourceCoreAcceptedHeaderWrites` runs such headers through the call root.

Main declarations: `Tests.SourceCoreAcceptedHeaderElements.HeaderShape` and the runtime check
`Tests.SourceCoreAcceptedHeaderElements.run`.
-/

section
set_option autoImplicit false
set_option Elab.async false
namespace Tests.SourceCoreAcceptedHeaderElements
open Solcore Frontend SourceInference SourceSemantics CoreLowering
open Tests.SourceCoreAcceptedFixture (compileFixture)
open CellAwareInvocationAcceptedBodyShape (ItemsShape itemsWith?)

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

/-- A `for` header vector of a row's Source of `ItemsShape`, and its coverage: every refined compiler tree of the
vector at that Source is covered, its writes to one element included. -/
structure HeaderShape (source : TypedSource) (items : List ForItemForm) : Type where
  shape : ItemsShape source (fun _ => True) items
  covered : ∀ {policy : SourceCoreLoops.Policy} {site : SourceCoreElaboration.ErrorSite} {result : Core.Ty}
    {reasonAt : ExpressionId → Core.Word} {next : SourceCoreLocalCell.Scope → Except SourceCoreBasic.Error Core.Expr}
    {finalScope : SourceCoreLocalCell.Scope} {finish : Core.Expr} {fuel : Nat} {scope : SourceCoreLocalCell.Scope}
    {code : Core.Expr}
    (tree : AcceptedNamedBodyFlow.Items policy source site result reasonAt next finalScope finish fuel scope items
      code),
    tree.Ready → CellAwareInvocationAcceptedForItems.ItemsCovered source tree

/-- The `for` headers of a Source, initializer and update, in node order. -/
def headers (source : TypedSource) : List (List ForItemForm × List ForItemForm) :=
  source.nodes.filterMap fun
    | .statement node =>
      match node.form with
      | .forLoop initializer _ post _ => some (initializer, post)
      | _ => none
    | .expression _ => none

/-- A header vector of `ItemsShape`, recognized, with its coverage. -/
def observeHeader (source : TypedSource) (items : List ForItemForm) (label : String) :
    IO (HeaderShape source items) :=
  match itemsWith? source (fun _ => True) admitted items with
  | some ⟨shape⟩ => pure ⟨shape, fun tree ready =>
      CellAwareInvocationAcceptedBodyShape.items_covered rfl tree ready shape⟩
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
  let _plainInitial ← observeHeader counted plainInitializer "counted's initializer"
  let _plainUpdate ← observeHeader counted plainPost "counted's update"
  IO.println "ACCEPTED_HEADER_ELEMENTS_PASS: headed's for headers, a[0] = value, a[1] ~= and a[2] += value, \
    are of ItemsShape and covered with their element writes, and so are counted's"

end Tests.SourceCoreAcceptedHeaderElements
end
