import Solcore.Frontend.Prepared
import Solcore.Frontend.Prepared.Dispatch.Adapter

/-!
# Declarations a module derives

The Rust compiler adds declarations of its own to a module before its bodies are checked:
- each `Generic` implementation that preparation plans (`Prepared.Module.withGenerics`);
- each contract's dispatch name types (`Prepared.prepareModule`).

`derived` gives them as declarations of the program, under the identities preparation allocates
(`Prepared.Module.declarationId?`) once each contract's dispatch adapters are in place
(`Prepared.Dispatch.withAdapters`), as the contract checks place them. A derived implementation has
the form the Rust compiler writes: `impl<ps> Generic<T<ps>, rep> { function from(x: T<ps>) returns
(rep) {…} function to(x: rep) returns (T<ps>) {…} }`. Each body matches on `x` with one arm per
constructor. A constructor is written qualified by its type (`T.C`), and its fields are bound as
`f0`, `f1`, … across the arms, in field order. `rep` is built from the written field types: a
constructor's fields form right-nested pairs, `()` when there are none, and the constructors form
right-nested `sum`s. Every span of a derived declaration is its data type's.

A data type declared in a contract is not derived here: its implementation would need the
contract's scope.
-/

set_option autoImplicit false

namespace Solcore.Frontend.FullSource.Derived

open Syntax Prepared

private def ident (s : SourceSpan) (text : String) : Identifier := ⟨s, text⟩

private def named (s : SourceSpan) (name : String) (args : List TypeExpr) : TypeExpr :=
  ⟨s, .named ⟨s, ⟨⟨ident s name, []⟩⟩⟩ (match args with
    | [] => none
    | a :: tail => some ⟨s, ⟨a, tail⟩⟩)⟩

private def productType (s : SourceSpan) : List TypeExpr → TypeExpr
  | [] => ⟨s, .tuple []⟩
  | [field] => field
  | first :: second :: rest => ⟨s, .tuple [first, productType s (second :: rest)]⟩

private def sumType (s : SourceSpan) : List TypeExpr → TypeExpr
  | [] => ⟨s, .tuple []⟩
  | [one] => one
  | first :: second :: rest => named s "sum" [first, sumType s (second :: rest)]

private def var (s : SourceSpan) (name : String) : Expr := ⟨s, .identifier (ident s name)⟩

private def call (s : SourceSpan) (callee : Expr) (args : List Expr) : Expr :=
  ⟨s, .call callee ⟨s, args⟩⟩

private def apply (s : SourceSpan) (name : String) (args : List Expr) : Expr :=
  call s (var s name) args

/-- `T.C`, a constructor qualified by its type. -/
private def qualified (s : SourceSpan) (type name : String) : Expr :=
  ⟨s, .field (var s type) s (ident s name)⟩

private def field (i : Nat) : String := s!"f{i}"

/-- The value a term describes. -/
private def termExpr (s : SourceSpan) (type : String) (ctorName : ProgramDataConstructorId → String) :
    Generic.Term → Expr
  | .field _ i => var s (field i)
  | .ctor _ id fields =>
    if fields.isEmpty then qualified s type (ctorName id)
    else call s (qualified s type (ctorName id)) (fields.map (termExpr s type ctorName))
  | .unit => ⟨s, .tuple ⟨s, []⟩⟩
  | .pair a b => ⟨s, .tuple ⟨s, [termExpr s type ctorName a, termExpr s type ctorName b]⟩⟩
  | .inl _ payload => apply s "inl" [termExpr s type ctorName payload]
  | .inr _ payload => apply s "inr" [termExpr s type ctorName payload]

private def constructorPattern (s : SourceSpan) (qualifiers : List String) (name : String)
    (args : List Pattern) : Pattern :=
  ⟨s, .constructor none (qualifiers.map (ident s)) (ident s name) (match args with
    | [] => none
    | a :: tail => some ⟨s, ⟨a, tail⟩⟩)⟩

/-- The pattern a term describes. -/
private def termPattern (s : SourceSpan) (type : String) (ctorName : ProgramDataConstructorId → String) :
    Generic.Term → Pattern
  | .field _ i => ⟨s, .binder (ident s (field i))⟩
  | .ctor _ id fields =>
    constructorPattern s [type] (ctorName id) (fields.map (termPattern s type ctorName))
  | .unit => ⟨s, .tuple ⟨s, []⟩⟩
  | .pair a b => ⟨s, .tuple ⟨s, [termPattern s type ctorName a, termPattern s type ctorName b]⟩⟩
  | .inl _ payload => constructorPattern s [] "inl" [termPattern s type ctorName payload]
  | .inr _ payload => constructorPattern s [] "inr" [termPattern s type ctorName payload]

private def method (s : SourceSpan) (name : String) (parameter result : TypeExpr)
    (arms : List (Pattern × Expr)) : ImplMethod :=
  let cases := arms.map fun (pattern, value) =>
    (⟨s, ⟨pattern, ⟨s, [⟨s, .returnStmt (some value)⟩]⟩⟩⟩ : MatchCase)
  let body : Statement := ⟨s, .matchWith ⟨s, ⟨var s "x", []⟩⟩ ⟨s, ⟨cases, none⟩⟩⟩
  let signature : FunctionSignature := ⟨s, ident s name, none,
    ⟨s, [⟨s, .typed none (ident s "x") parameter⟩]⟩, ⟨none, none⟩, some ⟨s, ⟨s, [result]⟩⟩, none⟩
  ⟨s, ⟨[], ⟨s, ⟨signature, ⟨s, [body]⟩, []⟩⟩⟩⟩

/-- The derived `Generic` implementation of a plan, as written syntax at `s`. -/
def genericImpl (s : SourceSpan) (plan : Generic.Plan) : ImplDecl :=
  let source := plan.dataType.source.value
  let parameters := (source.parameters.map fun ps => ps.elements.head :: ps.elements.tail).getD []
  let nominal := named s source.name.value (parameters.map fun p => named s p.value [])
  let fields := plan.dataType.constructors.map fun c =>
    (c.source.value.fields.map (·.elements)).getD []
  let rep := sumType s (fields.map (productType s))
  let ctorName := fun (id : ProgramDataConstructorId) =>
    ((plan.dataType.constructors.find? (·.id == id)).map (·.name)).getD ""
  let type := source.name.value
  let fromArms := plan.fromArms.map fun arm =>
    (termPattern s type ctorName arm.pattern, termExpr s type ctorName arm.result)
  let toArms := plan.toArms.map fun arm =>
    (termPattern s type ctorName arm.pattern, termExpr s type ctorName arm.result)
  ⟨s, {
    defaultMarker := none
    genericParameters := source.parameters
    traitName := ident s "$derive.Generic.Generic"
    headArguments := ⟨s, ⟨nominal, [rep]⟩⟩
    whereClause := none
    bodySpan := s
    methods := [method s "from" nominal rep fromArms, method s "to" rep nominal toArms] }⟩

/-- Why a module's derived declarations could not be formed. -/
inductive Error where
  | preparation (error : Prepared.Error)
  | adapters (error : Prepared.Dispatch.AdapterError)
  | derive (error : DeriveError)
  | derivedAbi (error : DerivedAbi.Error)
  | missingSum
  deriving Repr

/-- Whether preparation can add anything to a module: it holds a contract or a data type. -/
def derives (module : ProgramModule) : Bool :=
  module.source.items.any fun item => match item.value with
    | .contract _ | .enum _ => true
    | _ => false

/-- The declarations `module` derives in `environment`, whose catalog `signatures` holds the
module's data types: its contracts' dispatch name types, then its `Generic` implementations and
the ABI implementations derived beside them (`Module.withDerivedAbi`), in preparation's order. -/
def derived (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (module : ProgramModule) : Except Error (List ProgramDeclaration) := do
  unless derives module do return []
  let prepared ← (prepareModule module).mapError .preparation
  let prepared ← (Prepared.Dispatch.withAdapters prepared environment).mapError .adapters
  let some sum := (environment.builtinTypesNamed "sum").head? | throw .missingSum
  let prepared ← (prepared.withGenerics environment signatures sum.id).mapError .derive
  let prepared ← (prepared.withDerivedAbi environment).mapError .derivedAbi
  return prepared.declarations.filterMap fun d => do
    let id ← prepared.declarationId? d.origin.key
    match d.origin.key.generated, d.head with
    | some .dispatchName, _ => prepared.dataHead? d
    | some .genericImpl, .genericImpl plan =>
      guard (d.path.length == 2)
      let s := d.origin.span
      programDeclarationOfTopItem? module.id id.declarationIndex
        ⟨s, [], .impl (genericImpl s plan)⟩
    | some (.derivedAbi _), .derivedAbi plan =>
      guard (d.path.length == 2)
      programDeclarationOfTopItem? module.id id.declarationIndex
        ⟨d.origin.span, [], .impl (DerivedAbi.impl plan)⟩
    | _, _ => none

end Solcore.Frontend.FullSource.Derived
