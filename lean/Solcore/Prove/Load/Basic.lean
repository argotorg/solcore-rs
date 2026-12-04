import Lean.Data.Json
import Solcore.SourceSemantics.Dynamic.Evaluation
import Solcore.Frontend.SourceInference.Program

/-!
# Loading K documents: what every part shares

A K document (`solcore.k/1`) is read into values of the types the source semantics already
has. This file holds the reader's errors and its JSON accessors, the empty syntax nodes that
fill every `source` field (no dynamic rule reads one), and the module of a library.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)
open Solcore.Frontend

/-! ## Errors -/

/-- Why a reading stops. `bad`: the document is wrong (a name without a definition, an index
out of range, a field missing); nothing of it loads. `form`: the document holds a form the
Lean side cannot write yet; the definition that holds it is left out with this reason. -/
inductive Err where
  | bad (message : String)
  | form (form : String)
  deriving Repr, Inhabited

/-- A reading: a value, or why there is none. -/
abbrev D := Except Err

def bad {α : Type} (message : String) : D α := throw (.bad message)
def refuse {α : Type} (form : String) : D α := throw (.form form)

def ofJson {α : Type} (result : Except String α) : D α := result.mapError .bad

/-- The field `key` of an object. -/
def field (json : Json) (key : String) : D Json := ofJson (json.getObjVal? key)

/-- The field `key`, when the object has it. -/
def field? (json : Json) (key : String) : Option Json :=
  match json.getObjVal? key with
  | .ok value => some value
  | .error _ => none

def stringField (json : Json) (key : String) : D String := do ofJson (← field json key).getStr?
def natField (json : Json) (key : String) : D Nat := do ofJson (← field json key).getNat?
def boolField (json : Json) (key : String) : D Bool := do ofJson (← field json key).getBool?
def arrayField (json : Json) (key : String) : D (Array Json) := do
  ofJson (← field json key).getArr?

/-- The field `key` as a list, empty when the object has no such field. -/
def listField (json : Json) (key : String) : D (List Json) :=
  match field? json key with
  | some value => do return (← ofJson value.getArr?).toList
  | none => pure []

/-- The node kind of a statement, an expression or a pattern. -/
def kind (json : Json) : D String := stringField json "k"

/-! ## Empty syntax nodes -/

def emptySpan : Syntax.SourceSpan := ⟨⟨.standard, ""⟩, 0, 0⟩

def emptyIdentifier : Syntax.Identifier := ⟨emptySpan, ""⟩

def emptyFunctionSignature : Syntax.FunctionSignature := {
  span := emptySpan
  name := emptyIdentifier
  genericParameters := none
  parameters := ⟨emptySpan, []⟩
  modifiers := ⟨none, none⟩
  returnsClause := none
  whereClause := none
}

def emptyFunctionDecl : Syntax.FunctionDecl :=
  ⟨emptySpan, { signature := emptyFunctionSignature, body := ⟨emptySpan, []⟩ }⟩

def emptyEnumConstructor : Syntax.EnumConstructor :=
  ⟨emptySpan, { leadingComments := [], name := emptyIdentifier, fields := none }⟩

def emptyEnumDecl : Syntax.EnumDecl :=
  ⟨emptySpan, {
    deriveAttribute := none
    name := emptyIdentifier
    parameters := none
    bodySpan := emptySpan
    constructors := [] }⟩

def emptyTraitMethod : Syntax.TraitMethod :=
  ⟨emptySpan, {
    leadingComments := []
    signature := emptyFunctionSignature
    semicolon := emptySpan }⟩

def emptyTraitDecl : Syntax.TraitDecl :=
  ⟨emptySpan, {
    name := emptyIdentifier
    genericParameters := ⟨emptySpan, ⟨emptyIdentifier, []⟩⟩
    whereClause := none
    bodySpan := emptySpan
    methods := [] }⟩

def emptyImplMethod : Syntax.ImplMethod :=
  ⟨emptySpan, { leadingComments := [], declaration := emptyFunctionDecl }⟩

def emptyTypeExpr : Syntax.TypeExpr :=
  ⟨emptySpan, .named ⟨emptySpan, ⟨⟨emptyIdentifier, []⟩⟩⟩ none⟩

def emptyImplDecl : Syntax.ImplDecl :=
  ⟨emptySpan, {
    defaultMarker := none
    genericParameters := none
    traitName := emptyIdentifier
    headArguments := ⟨emptySpan, ⟨emptyTypeExpr, []⟩⟩
    whereClause := none
    bodySpan := emptySpan
    methods := [] }⟩

/-! ## A library's module -/

/-- The one module that stands for a library: its path is the one segment `name`. -/
def libraryModule (library : Workspace.LibraryId) (name : String)
    (valid : Workspace.pathSegmentTextValid name = true) : Workspace.ModuleId :=
  ⟨library, ⟨[⟨name, valid⟩], List.cons_ne_nil _ _⟩⟩

/-- The module of the library a document names: `std` and `main` load. -/
def moduleOf (library : String) : D Workspace.ModuleId :=
  if library = "std" then
    pure (libraryModule .standard "std" (by decide))
  else if library = "main" then
    pure (libraryModule .main "main" (by decide))
  else
    bad s!"library {library}: only the libraries std and main load yet"

end Solcore.Prove.Load
