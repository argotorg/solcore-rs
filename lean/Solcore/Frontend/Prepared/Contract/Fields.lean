import Solcore.Frontend.Prepared.Contract.Syntax

/-! Elaborate contract-field occurrences into calls to their prepared references
and std's storage operations. Lexical binders shadow fields. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open Syntax TypeSystem

structure Field where
  declaration : ContractField
  type : Ty
  /-- Reference annotations at successive mapping/array subscripts. -/
  references : List TypeExpr
  deriving Repr

structure Fields where
  members : List Field
  mappingId : Option Resolved.DeclarationId
  arrayId : Option Resolved.DeclarationId
  deriving Repr

inductive FieldError where
  | wholeMapping (target : SourceSpan)
  | traversal (span : SourceSpan)
  deriving Repr

private def Fields.element? (fields : Fields) : Ty → Option Ty
  | .application (.application (.constructor (.declaration id)) _) value =>
    if fields.mappingId == some id then some value else none
  | .application (.constructor (.declaration id)) value =>
    if fields.arrayId == some id then some value else none
  | _ => none

private def Fields.isMapping (fields : Fields) : Ty → Bool
  | .application (.application (.constructor (.declaration id)) _) _ => fields.mappingId == some id
  | .mapping .. => true
  | _ => false

private structure Scope where
  fields : Fields
  locals : List String

private def Scope.field? (c : Scope) (name : String) : Option Field :=
  if c.locals.contains name then none else c.fields.members.find? (·.declaration.value.name.value == name)

private def parameterName : LambdaParameter → String
  | ⟨_, .inferred n⟩ | ⟨_, .typed _ n _⟩ => n.value
  | _ => ""

private def patternNames : Nat → Pattern → List String
  | 0, _ => []
  | n+1, p => match p.value with
    | .binder id => [id.value]
    | .constructor _ _ _ args => (args.map (·.elements.toList)).getD [] |>.flatMap (patternNames n)
    | .group inner => patternNames n inner
    | .tuple ps => ps.elements.flatMap (patternNames n)
    | _ => []

private def binary : ValueAssignOp → Option BinaryOp
  | .equal => none
  | .add => some .add | .subtract => some .subtract | .multiply => some .multiply
  | .divide => some .divide | .modulo => some .modulo | .bitAnd => some .bitAnd
  | .bitOr => some .bitOr | .bitXor => some .bitXor | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight | .uncheckedAdd => some .uncheckedAdd
  | .uncheckedSubtract => some .uncheckedSubtract | .uncheckedMultiply => some .uncheckedMultiply
  | .uncheckedDivide => some .uncheckedDivide | .uncheckedModulo => some .uncheckedModulo

private structure Place where
  reference : Expr
  type : Ty
  indexed : Bool
  annotation : Option TypeExpr
  remaining : List TypeExpr

private def load (s : SourceSpan) (p : Expr) := method s "CanStore" "load" [p]

/-- Source use sites retained for inference errors that carry only a name. -/
private abbrev M := StateT (List Identifier) (Except FieldError)

mutual
  private def place (c : Scope) : Nat → Expr → M (Option Place)
    | 0, e => throw (.traversal e.span)
    | n+1, e => do
      match e.value with
      | .identifier name => return (c.field? name.value).map fun f =>
          ⟨call e.span (fieldName f.declaration.value.name) [], f.type, false, none, f.references⟩
      | .group inner => place c n inner
      | .index base _ key =>
        let some p ← place c n base | return none
        let some value := c.fields.element? p.type | return none
        return some ⟨call e.span "lidx" [p.reference, ← expr c n key], value, true, p.remaining.head?, p.remaining.drop 1⟩
      | _ => return none

  private def expr (c : Scope) : Nat → Expr → M Expr
    | 0, e => throw (.traversal e.span)
    | n+1, e => do
      if let some p ← place c n e then
        if let .application (.constructor (.declaration id)) _ := p.type then
          if c.fields.arrayId == some id then return p.reference
        return load e.span p.reference
      let visit := expr c n
      let args := fun (a : DelimitedList Expr) => do return {a with elements := ← a.elements.mapM visit}
      let value : ExprValue ← match e.value with
        | .identifier id => do
          unless c.locals.contains id.value do modify (id :: ·)
          pure e.value
        | .dotConstructor d name as => pure (.dotConstructor d name (← as.mapM args))
        | .lambda k ps ty body =>
          let inner :=  {c with locals := ps.elements.map parameterName ++ c.locals}
          pure (.lambda k ps ty (← block inner n body))
        | .unary op rhs => pure (.unary op (← visit rhs))
        | .binary lhs op rhs => pure (.binary (← visit lhs) op (← visit rhs))
        | .index b s i => pure (.index (← visit b) s (← visit i))
        | .call f as => pure (.call (← visit f) (← args as))
        | .field b dot id => pure (.field (← visit b) dot id)
        | .conditional cond q yes colon no => pure (.conditional (← visit cond) q (← visit yes) colon (← visit no))
        | .group inner => pure (.group (← visit inner))
        | .tuple as => pure (.tuple (← args as))
        | .array as => pure (.array (← args as))
        | .newArray k ty len => pure (.newArray k ty (← visit len))
        | .slice b s a colon z => pure (.slice (← visit b) s (← a.mapM visit) colon (← z.mapM visit))
        | v => pure v
      return {e with value}

  private def assign (c : Scope) (n : Nat) (s : SourceSpan) (target : Expr)
      (op : Option (Located ValueAssignOp)) (rhs : Option Expr) : M Statement := do
    let val ← rhs.mapM (expr c n)
    if let some p ← place c n target then
      if c.fields.isMapping p.type then throw (.wholeMapping target.span)
      let ref := if p.indexed then ident target.span "$place" else p.reference
      let value := match op, val with
        | some o, some v => match binary o.value with
          | some b => ⟨s, .binary (load target.span ref) ⟨o.span, b⟩ v⟩
          | none => v
        | _, _ => ⟨s, .unary ⟨s, .bitNot⟩ (load target.span ref)⟩
      if p.indexed then
        return ⟨s, .block [bind s "$place" p.annotation p.reference,
          exprStmt (method s "CanStore" "store" [ref, value])]⟩
      return exprStmt (method s "Assign" "assign" [ref, value])
    let lhs ← expr c n target
    match op, val with
    | some o, some v => return ⟨s, .assignValue lhs o v⟩
    | _, _ => return ⟨s, .assignBitNot lhs s⟩

  private def forItems (c : Scope) (n : Nat) (items : List ForItem) : M (List ForItem × Scope) := do
    let mut scope := c
    let mut out := #[]
    for item in items do
      let values ← match item.value with
        | .letDecl name ty init => do
          let v ← init.mapM (expr scope n)
          pure [.letDecl name ty v]
        | .expression e => do pure [.expression (← expr scope n e)]
        | .assignValue t op v => do header (← assign scope n item.span t op v)
        | .assignBitNot t _ => do header (← assign scope n item.span t none none)
      if let .letDecl name _ _ := item.value then scope := {scope with locals := name.value :: scope.locals}
      out := out ++ (values.map (Located.mk item.span)).toArray
    return (out.toList, scope)
  where
    single (s : Statement) : M ForItemValue := match s.value with
      | .letDecl name ty init => pure (.letDecl name ty init)
      | .assignValue t o v => pure (.assignValue t o v)
      | .assignBitNot t op => pure (.assignBitNot t op)
      | .expression e _ => pure (.expression e)
      | _ => throw (.traversal s.span)
    header (s : Statement) : M (List ForItemValue) := match s.value with
      | .block ss => ss.mapM single
      | _ => do pure [← single s]

  private def stmt (c : Scope) : Nat → Statement → M Statement
    | 0, s => throw (.traversal s.span)
    | n+1, s => do
      let visit := expr c n
      let value : StatementValue ← match s.value with
        | .assignValue t op v => pure ((← assign c n s.span t op v).value)
        | .assignBitNot t _ => pure ((← assign c n s.span t none none).value)
        | .letDecl name ty init => pure (.letDecl name ty (← init.mapM visit))
        | .expression e semi => pure (.expression (← visit e) semi)
        | .returnStmt v => pure (.returnStmt (← v.mapM visit))
        | .ifThen cond t f => pure (.ifThen (← visit cond) (← block c n t) (← f.mapM (block c n)))
        | .whileLoop cond b => pure (.whileLoop (← visit cond) (← block c n b))
        | .block ss => pure (.block (← block c n ⟨s.span, ss⟩).value)
        | .forLoop h init cond post b => do
          let (is, scope) ← forItems c n init
          pure (.forLoop h is (← expr scope n cond) (← forItems scope n post).1 (← block scope n b))
        | .matchWith scrutinees arms => do
          let head ← visit scrutinees.elements.head
          let tail ← scrutinees.elements.tail.mapM visit
          let cases ← arms.value.cases.mapM fun a => do
            let scope := {c with locals := patternNames n a.value.pattern ++ c.locals}
            return {a with value := {a.value with body := ← block scope n a.value.body}}
          pure (.matchWith ⟨scrutinees.span, ⟨head, tail⟩⟩
            ⟨arms.span, ⟨cases, ← arms.value.defaultBody.mapM (block c n)⟩⟩)
        | v => pure v
      return {s with value}

  private def block (c : Scope) : Nat → Block → M Block
    | 0, b => throw (.traversal b.span)
    | n+1, b => do
      let mut scope := c
      let mut ss := #[]
      for s in b.value do
        ss := ss.push (← stmt scope n s)
        if let .letDecl id _ _ := s.value then scope := {scope with locals := id.value :: scope.locals}
      return {b with value := ss.toList}
end

def Fields.lower (fields : Fields) (locals : List String) (b : Block) (fuel : Nat) :
    Except FieldError (Block × List Identifier) := do
  let (out, uses) ← (block ⟨fields, locals⟩ fuel b).run []
  return (out, uses.reverse)

end Solcore.Frontend.Prepared.Contract
