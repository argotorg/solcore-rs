import Solcore.Frontend.SourceInference.Resolution
import Solcore.Frontend.SourceTypeIdentity.Functions

set_option autoImplicit false

namespace Solcore.Frontend.SourceInference.SourceOperators

open Syntax Detail

private def ident (at_ : SourceSpan) (name : String) : Expr :=
  ⟨at_, .identifier ⟨at_, name⟩⟩

private def call (span : SourceSpan) (callee : Expr) (args : List Expr) : Expr :=
  ⟨span, .call callee ⟨span, args⟩⟩

/-- Generated qualifiers cannot be spelled by a source identifier. Operator lookup can see
methods through an import even when the selected import did not bring the trait's name. -/
private def method (span token : SourceSpan) (trait name : String) (args : List Expr) : Expr :=
  call span ⟨token, .field (ident token ("$operator." ++ trait)) token ⟨token, name⟩⟩ args

private def dispatch (span token : SourceSpan) (target : OperatorDispatch) (args : List Expr) : Expr :=
  match target with
  | .traitMethod t m => method span token t m args
  | .function f => call span (ident token f) args

/-- An operand of `&&` or `||` is at `bool`, where the Rust compiler reads `.true` and `.false`
(with no arguments, or with `()`) as the booleans. The rewrite to a conditional puts the right
operand where no type may be expected, so such an operand becomes the boolean it reads as. -/
private def booleanOperand (e : Expr) : Expr :=
  match e.value with
  | .dotConstructor _ name arguments =>
    if (name.value == "true" || name.value == "false") &&
        (arguments.map (·.elements.isEmpty)).getD true then ident e.span name.value
    else e
  | _ => e

private def binary (span : SourceSpan) (op : Located BinaryOp) (l r : Expr) : Expr :=
  match op.value with
  | .logicalAnd =>
    ⟨span, .conditional (booleanOperand l) op.span (booleanOperand r) op.span
      (ident op.span "false")⟩
  | .logicalOr =>
    ⟨span, .conditional (booleanOperand l) op.span (ident op.span "true") op.span
      (booleanOperand r)⟩
  | .shiftLeft => method span op.span "Shl" "bshl" [l, r]
  | .shiftRight => method span op.span "Shr" "bshr" [l, r]
  | other => match binaryOperatorDispatch other with
    | .function _ => ⟨span, .binary l op r⟩
    | target => dispatch span op.span target [l, r]

/-- A call of std's function `name` by identity, whatever the module imports or declares. -/
private def stdCall (span token : SourceSpan) (name : String) (args : List Expr) : Expr :=
  call span ⟨token, .field (ident token "$std") token ⟨token, name⟩⟩ args

private def decimal (span : SourceSpan) (n : Nat) : Expr :=
  ⟨span, .literal ⟨span, .decimal (toString n)⟩⟩

/-- An array literal is std's memory array, as the Rust compiler's specializer lowers it:
`arrayLitNew(n)`, then each element stored at its index by `arrayLitInit`, which returns the array,
in order. The allocation comes first and the elements are evaluated left to right, each before it is
stored. -/
private def arrayLiteral (span brackets : SourceSpan) (elements : List Expr) : Expr :=
  elements.zipIdx.foldl (fun array (element, index) =>
      stdCall span brackets "arrayLitInit" [array, decimal brackets index, element])
    (stdCall span brackets "arrayLitNew" [decimal brackets elements.length])

private def compound : ValueAssignOp → Option BinaryOp
  | .equal => none
  | .add => some .add | .subtract => some .subtract | .multiply => some .multiply
  | .divide => some .divide | .modulo => some .modulo
  | .uncheckedAdd => some .uncheckedAdd | .uncheckedSubtract => some .uncheckedSubtract
  | .uncheckedMultiply => some .uncheckedMultiply | .uncheckedDivide => some .uncheckedDivide
  | .uncheckedModulo => some .uncheckedModulo | .bitAnd => some .bitAnd | .bitOr => some .bitOr
  | .bitXor => some .bitXor | .shiftLeft => some .shiftLeft | .shiftRight => some .shiftRight

def indexCall (mode : String) (span token : SourceSpan) (args : List Expr) : Expr :=
  call span ⟨token, .field (ident token ("$index." ++ mode)) token ⟨token, "lookup"⟩⟩ args

/-- A nested storage index passes its reference to the next index. A regular
collection passes the value returned by its RValueIdxAccess instance. -/
private def indexBase (e : Expr) : Expr :=
  match e with
  | ⟨s, .call ⟨t, .field ⟨_, .identifier q⟩ _ _⟩ xs⟩ =>
    if q.value == "$index.read" then indexCall "base" s t xs.elements else e
  | ⟨s, .group x⟩ => ⟨s, .group (indexBase x)⟩
  | _ => e

/-- Both statement and loop-header updates use the same place. A storage reference can
perform work to compute its slot. Bind the reference before reading it or running the RHS. -/
private def update (span token : SourceSpan) (target : Expr) (value : Expr → Expr)
    (reads : Bool) : List ForItem :=
  match target.value with
  | .index base brackets key =>
    let atIndex := indexBase base
    if reads then
      let binding (what : String) : Identifier := ⟨brackets, "$place." ++ what ++ toString brackets.startByte⟩
      let baseName := binding "base"
      let keyName := binding "key"
      let refName := binding "ref"
      let b := ident base.span baseName.value
      let k := ident brackets keyName.value
      let r := ident brackets refName.value
      let load := call target.span ⟨brackets, .field (ident brackets "$update") brackets ⟨brackets, "load"⟩⟩ [b,k,r]
      let store := call span ⟨token, .field (ident token "$update") token ⟨token, "store"⟩⟩ [b,r,value load]
      [⟨span, .letDecl baseName none (some atIndex)⟩,
       ⟨span, .letDecl keyName none (some key)⟩,
       ⟨span, .letDecl refName none (some (indexCall "compound" target.span brackets [b,k]))⟩,
       ⟨span, .expression store⟩]
    else
      let name : Identifier := ⟨brackets, "$place.base" ++ toString brackets.startByte⟩
      let b := ident base.span name.value
      let place := indexCall "ref" target.span brackets [b, key]
      let store := call span ⟨token, .field (ident token "$update") token ⟨token, "store"⟩⟩ [b,place,value target]
      [⟨span, .letDecl name none (some atIndex)⟩, ⟨span, .expression store⟩]
  | _ => [⟨span, .assignValue target ⟨token, .equal⟩ (value target)⟩]

private def asStatement (item : ForItem) : Statement := ⟨item.span, match item.value with
  | .letDecl n t v => .letDecl n t v
  | .expression e => .expression e true
  | .assignValue t op v => .assignValue t op v
  | .assignBitNot t op => .assignBitNot t op⟩

mutual

def expression : Nat → Expr → Except Error Expr
  | 0, _ => .error .nestingLimit
  | f+1, e => do
    let go := expression f
    let v ← match e.value with
      | .binary l op r => return binary e.span op (← go l) (← go r)
      | .unary op x =>
        match unaryOperatorDispatch op.value with
        | .function _ => pure (.unary op (← go x))
        | target => return dispatch e.span op.span target [← go x]
      | .index b s i => return indexCall "read" e.span s [indexBase (← go b), ← go i]
      | .field b s n => pure (.field (← go b) s n)
      | .group x => pure (.group (← go x))
      | .call c args => pure (.call (← go c) {args with elements := ← args.elements.mapM go})
      | .conditional c q t s x => pure (.conditional (← go c) q (← go t) s (← go x))
      | .tuple xs => pure (.tuple {xs with elements := ← xs.elements.mapM go})
      | .array xs => return arrayLiteral e.span xs.span (← xs.elements.mapM go)
      | .newArray k t x => pure (.newArray k t (← go x))
      | .slice b s l _ r =>
        let name := match l, r with
          | some _, some _ => "sliceRange" | some _, none => "sliceFrom"
          | none, some _ => "sliceTo" | none, none => "sliceAll"
        let args := (← go b) :: ((← l.mapM go).toList ++ (← r.mapM go).toList)
        return call e.span ⟨s, .field (ident s "$std") s ⟨s, name⟩⟩ args
      | .lambda k ps t b => pure (.lambda k ps t {b with value := ← b.value.mapM (stmt f)})
      | .dotConstructor s n (some xs) =>
        pure (.dotConstructor s n (some {xs with elements := ← xs.elements.mapM go}))
      | other => pure other
    pure {e with value := v}

private def targetExpr : Nat → Expr → Except Error Expr
  | 0, _ => .error .nestingLimit
  | f+1, e => do
    match e.value with
    | .group inner => targetExpr f inner
    | .index b s i => return {e with value := .index (← expression f b) s (← expression f i)}
    | _ => expression f e

private def item : Nat → ForItem → Except Error (List ForItem)
  | 0, _ => .error .nestingLimit
  | f+1, i => do
    match i.value with
    | .letDecl n t v => return [⟨i.span, .letDecl n t (← v.mapM (expression f))⟩]
    | .expression e => return [⟨i.span, .expression (← expression f e)⟩]
    | .assignValue t op rhs =>
      let t ← targetExpr f t
      let rhs ← expression f rhs
      let operation := compound op.value
      return update i.span op.span t (fun l =>
        (operation.map fun o => binary i.span ⟨op.span,o⟩ l rhs).getD rhs) operation.isSome
    | .assignBitNot t op =>
      return update i.span op (← targetExpr f t) (fun l => method i.span op "BitNot" "bnot" [l]) true

private def stmt : Nat → Statement → Except Error Statement
  | 0, _ => .error .nestingLimit
  | f+1, s => do
    let go := expression f
    let block := fun (b : Block) => (fun ss => {b with value := ss}) <$> b.value.mapM (stmt f)
    let items := fun xs => List.flatten <$> xs.mapM (item f)
    let assignment := fun (i : ForItemValue) => do
      match (← item f ⟨s.span, i⟩).map asStatement with
      | [single] => pure single.value
      | sequence => pure (.block sequence)
    let v ← match s.value with
      | .assignValue t o r => assignment (.assignValue t o r)
      | .assignBitNot t o => assignment (.assignBitNot t o)
      | .letDecl n t v => pure (.letDecl n t (← v.mapM go))
      | .expression e semi => pure (.expression (← go e) semi)
      | .returnStmt e => pure (.returnStmt (← e.mapM go))
      | .ifThen c b d => pure (.ifThen (← go c) (← block b) (← d.mapM block))
      | .whileLoop c b => pure (.whileLoop (← go c) (← block b))
      | .forLoop h i c p b => pure (.forLoop h (← items i) (← go c) (← items p) (← block b))
      | .block xs => pure (.block (← xs.mapM (stmt f)))
      | .matchWith es arms =>
        let scrutinees := {es with elements := ⟨← go es.elements.head, ← es.elements.tail.mapM go⟩}
        let cases ← arms.value.cases.mapM fun c => do
          return {c with value := {c.value with body := ← block c.value.body}}
        pure (.matchWith scrutinees {arms with value := ⟨cases, ← arms.value.defaultBody.mapM block⟩})
      | other => pure other
    pure {s with value := v}

end

/-- Elaborate operator sugar in a parsed body after unchecked scopes and signed literals
have been marked. The checker supplies its ordinary source nesting budget. -/
def prepare (fuel : Nat) (source : FunctionDecl) : Except Error FunctionDecl := do
  let body := source.value.body
  let statements ← body.value.mapM (stmt fuel)
  return {source with value := {source.value with body := {body with value := statements}}}

/-- Resolve an operator in the current scope, then through the unique method exposed by
its imported modules and their public namespaces. -/
def traitCandidatesForCall (context : Context) (qualifier methodName : String) :
    Except Error (List ProgramDeclaration) := do
  if qualifier.startsWith "$stdTrait." then
    let name := (qualifier.drop "$stdTrait.".length).toString
    return (standardModuleId? ["std"]).toList.flatMap (context.environment.localTraitsNamed · name)
  if qualifier.startsWith "$index." then
    let trait := if qualifier == "$index.ref" || qualifier == "$index.compound" then
      "LValueIdxAccess" else "RValueIdxAccess"
    return (standardModuleId? ["std"]).toList.flatMap (context.environment.localTraitsNamed · trait)
  unless qualifier.startsWith "$operator." do return ← traitCandidates context qualifier
  let name := (qualifier.drop "$operator.".length).toString
  let declares := fun (d : ProgramDeclaration) =>
    (context.signatures.trait? d.id).any fun tr => tr.methods.any (·.name == methodName)
  let qualified := fun (c : Context) => do
    let visibility ← c.visibility.mapError Error.importVisibility
    return (c.environment.traitsNamed name).filter fun d => declares d && visibility.namespaceTraitIds.contains d.id
  let here := (← traitCandidates context name).filter declares
  unless here.isEmpty do return here
  let imported := context.environment.importedModules context.scope.currentModule
  let candidates ← imported.flatMapM fun m => do
    let c := {context with scope := {context.scope with currentModule := m}}
    let direct := (← traitCandidates c name).filter declares
    if !direct.isEmpty then return direct
    qualified c
  let unique := candidates.eraseDupsBy (fun a b => a.id == b.id)
  if let [_] := unique then return unique
  qualified context

end Solcore.Frontend.SourceInference.SourceOperators
