import Solcore.Frontend.Prepared.Module

/-! Source syntax shared by generated contract functions. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open Syntax

def ident (s : SourceSpan) (name : String) : Expr := ⟨s, .identifier ⟨s, name⟩⟩

def call (s : SourceSpan) (name : String) (args : List Expr) : Expr :=
  ⟨s, .call (ident s name) ⟨s, args⟩⟩

def method (s : SourceSpan) (trait name : String) (args : List Expr) : Expr :=
  ⟨s, .call ⟨s, .field (ident s trait) s ⟨s, name⟩⟩ ⟨s, args⟩⟩

def namedType (s : SourceSpan) (name : String) (args : List TypeExpr := []) : TypeExpr :=
  ⟨s, .named ⟨s, ⟨⟨⟨s, name⟩, []⟩⟩⟩ (match args with
    | [] => none | first :: rest => some ⟨s, ⟨first, rest⟩⟩)⟩

def exprStmt (e : Expr) : Statement := ⟨e.span, .expression e true⟩

def ret (e : Expr) : Statement := ⟨e.span, .returnStmt (some e)⟩

def unit (s : SourceSpan) : Expr := ⟨s, .tuple ⟨s, []⟩⟩

def bind (s : SourceSpan) (name : String) (t : Option TypeExpr) (v : Option Expr) : Statement :=
  ⟨s, .letDecl ⟨s, name⟩ t v⟩

/-- Generated field references occupy an unspellable value name in the checker.
Public names and references in the checked graph use the declaration identity. -/
def fieldName (field : Identifier) : String := "$solcore$field$" ++ field.value

def fieldRefBody (place : FieldPlace) : Block :=
  let s := place.field.span
  let layout := Id.run (place.layout pure (fun t rest => ⟨s, .tuple [t, rest]⟩) (⟨s, .tuple []⟩ : TypeExpr))
  ⟨s, [ret (call s "storage" [method s "StorageSize" "size" [⟨s, .proxy s layout⟩]])]⟩

end Solcore.Frontend.Prepared.Contract
