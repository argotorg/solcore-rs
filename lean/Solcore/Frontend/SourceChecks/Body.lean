import Solcore.Frontend.SourceInference.Expression

/-! The source actions used by full-source body checks, before rewriting or specialization. -/
namespace Solcore.Frontend.SourceChecks
open Syntax SourceInference

structure Diagnostic where
  code : String
  span : SourceSpan
  message : String
  related : Option SourceSpan := none
  additionalRelated : List SourceSpan := []
  deriving Repr, BEq

/-- Keep the written places and binders, including those that inference rewrites. -/
inductive Action where
  | seq (items : List Action)
  | block (body : Action)
  | declare (span : SourceSpan) (name : Identifier) (annotation : Option TypeExpr) (initialized : Bool)
  /-- The written base of each read or write, before lowering an update. -/
  | indexBase (base : Expr)
  | read (name : Identifier)
  | write (name : Identifier)
  /-- An assignment of `value` to `target`; `span` is the statement's, its `;` included. -/
  | place (span : SourceSpan) (target : Expr) (value : Expr)
  | pattern (names : List Identifier)
  /-- The names the `declare` or `pattern` just before it bound are bound to `value`: an
  unannotated `let`'s initializer, or the scrutinee of a `match` with one scrutinee. -/
  | initializes (names : List Identifier) (value : Expr)
  | choice (arms : List Action)
  | loop (init cond body post : Action)
  | lambda (span : SourceSpan) (params : List LambdaParameter) (body : Action)
  | assembly (body : List YulStmt)
  | exitPath
  | continuePath
  deriving Inhabited

def lambdaParameterName (param : LambdaParameter) : Option Identifier :=
  match param.value with
  | .inferred name | .typed _ name _ => some name
  | .error => none

/-- Parentheses preserve the identity of a whole-local assignment target. -/
private def assignedName : ExprValue → Option Identifier
  | .identifier name => some name
  | .group inner => assignedName inner.value
  | _ => none
termination_by v => sizeOf v
decreasing_by cases inner; simp_wf; omega

private def assignment (span : SourceSpan) (target : Expr) (op : ValueAssignOp) (value : Expr)
    (lhs rhs : Action) : Action :=
  match assignedName target.value with
  | some name =>
    let inputs := if op == .equal then [rhs] else [lhs, rhs]
    .seq ([.place span target value] ++ inputs ++ [.write name])
  | none => .seq [.place span target value, lhs, rhs]

private def bitNotAssignment (span : SourceSpan) (target : Expr) (lhs : Action) : Action :=
  .seq ([.place span target target, lhs] ++ (assignedName target.value).toList.map Action.write)

private abbrev empty : Action := .seq []

/-- An unannotated `let`'s name is bound to its initializer. -/
private def initializes (name : Identifier) (annotation : Option TypeExpr) (value : Option Expr) :
    List Action :=
  match annotation, value with
  | none, some e => [.initializes [name] e]
  | _, _ => []

theorem locatedSize [SizeOf α] (x : Located α) :
    sizeOf x = 1 + sizeOf x.span + sizeOf x.value := by cases x; rfl

theorem delimitedSize [SizeOf α] (x : DelimitedList α) :
    sizeOf x = 1 + sizeOf x.span + sizeOf x.elements := by cases x; rfl

theorem nonemptySize [SizeOf α] (x : NonemptyList α) :
    sizeOf x = 1 + sizeOf x.head + sizeOf x.tail := by cases x; rfl

private theorem delimitedNonemptySize [SizeOf α] (x : NonemptyDelimitedList α) :
    sizeOf x = 1 + sizeOf x.span + sizeOf x.elements := by cases x; rfl

private theorem armSize (x : MatchCaseValue) :
    sizeOf x = 1 + sizeOf x.pattern + sizeOf x.body := by cases x; simp

private theorem armsSize (x : MatchArmsValue) :
    sizeOf x = 1 + sizeOf x.cases + sizeOf x.defaultBody := by cases x; simp

theorem memberSize [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) :
    sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem h

local macro "source_decreasing" : tactic => `(tactic|
  all_goals
    simp_wf
    try (have := memberSize (by assumption))
    simp only [locatedSize, delimitedSize, nonemptySize, delimitedNonemptySize,
      armSize, armsSize, List.cons.sizeOf_spec, Option.some.sizeOf_spec] at *
    first | omega | grind only [→ memberSize, locatedSize, delimitedSize, nonemptySize,
      delimitedNonemptySize, armSize, armsSize])

private def patternParts (xs : List (List Identifier × Action)) : List Identifier × Action :=
  (xs.flatMap Prod.fst, .seq (xs.map Prod.snd))

mutual
  def pattern (v : PatternValue) : List Identifier × Action :=
    match v with
    | .binder name => ([name], empty)
    | .wildcard .. | .literal .. | .error | .constructor _ _ _ none => ([], empty)
    | .comptime _ e => ([], expression e.span e.value)
    | .group p => pattern p.value
    | .tuple args => patternParts (args.elements.map fun it => pattern it.value)
    | .constructor _ _ _ (some args) => patternParts (
        pattern args.elements.head.value :: args.elements.tail.map fun it => pattern it.value)
  termination_by sizeOf v
  decreasing_by source_decreasing

  def expression (span : SourceSpan) (v : ExprValue) : Action :=
    match v with
    | .identifier n => .read n
    | .literal _ | .proxy .. | .error => empty
    | .dotConstructor _ _ none => empty
    | .dotConstructor _ _ (some args) => .seq (args.elements.map (fun it => expression it.span it.value))
    | .lambda _ params _ body =>
      .lambda span params.elements
        (.seq (body.value.map fun it => statement it.span it.value))
    | .unary _ inner | .group inner | .field inner .. | .newArray _ _ inner => expression inner.span inner.value
    | .binary l _ r => .seq [expression l.span l.value, expression r.span r.value]
    | .index l _ r => .seq [.indexBase l, expression l.span l.value, expression r.span r.value]
    | .call f args => .seq (expression f.span f.value :: args.elements.map (fun it => expression it.span it.value))
    | .conditional c _ t _ f =>
      .seq [expression c.span c.value, .choice [expression t.span t.value, expression f.span f.value]]
    | .tuple es | .array es => .seq (es.elements.map (fun it => expression it.span it.value))
    | .slice base _ start _ stop =>
      let lo := match start with | some it => [expression it.span it.value] | none => []
      let hi := match stop with | some it => [expression it.span it.value] | none => []
      .seq (expression base.span base.value :: lo ++ hi)
  termination_by sizeOf v
  decreasing_by source_decreasing

  def forItem (span : SourceSpan) (v : ForItemValue) : Action :=
    match v with
    | .letDecl n ty e =>
      let init := match e with | some it => [expression it.span it.value] | none => []
      .seq (init ++ [.declare span n ty e.isSome] ++ initializes n ty e)
    | .expression e => expression e.span e.value
    | .assignBitNot e _ => bitNotAssignment span e (expression e.span e.value)
    | .assignValue l op r => assignment span l op.value r (expression l.span l.value) (expression r.span r.value)
  termination_by sizeOf v
  decreasing_by source_decreasing

  def statement (span : SourceSpan) (v : StatementValue) : Action :=
    match v with
    | .letDecl n ty e =>
      let init := match e with | some it => [expression it.span it.value] | none => []
      .seq (init ++ [.declare span n ty e.isSome] ++ initializes n ty e)
    | .returnStmt e =>
      let result := match e with | some it => [expression it.span it.value] | none => []
      .seq (result ++ [.exitPath])
    | .expression e _ => expression e.span e.value
    | .assignBitNot e _ => bitNotAssignment span e (expression e.span e.value)
    | .assignValue l op r => assignment span l op.value r (expression l.span l.value) (expression r.span r.value)
    | .block ss => .block (.seq (ss.map (fun it => statement it.span it.value)))
    | .ifThen c yes no =>
      let other := match no with
        | some b => b.value.map fun it => statement it.span it.value
        | none => []
      .seq [expression c.span c.value,
        .choice [.seq (yes.value.map fun it => statement it.span it.value), .seq other]]
    | .forLoop _ init c post body =>
      .loop (.seq (init.map fun it => forItem it.span it.value)) (expression c.span c.value)
        (.seq (body.value.map fun it => statement it.span it.value))
        (.seq (post.map fun it => forItem it.span it.value))
    | .whileLoop c body =>
      .loop empty (expression c.span c.value) (.seq (body.value.map fun it => statement it.span it.value)) empty
    | .matchWith es ⟨_, ⟨cases, defaultBody⟩⟩ =>
      let scrutinees := expression es.elements.head.span es.elements.head.value ::
        es.elements.tail.map fun it => expression it.span it.value
      let over : List Identifier → List Action := match es.elements.tail with
        | [] => fun names => [.initializes names es.elements.head]
        | _ => fun _ => []
      let arms := cases.map fun arm =>
        let (names, reads) := pattern arm.value.pattern.value
        Action.seq (reads :: .pattern names :: over names ++
          arm.value.body.value.map fun it => statement it.span it.value)
      let other := match defaultBody with
        | some b => [Action.seq (b.value.map fun it => statement it.span it.value)]
        | none => []
      .seq (scrutinees ++ [.choice (arms ++ other)])
    | .assembly body => .assembly body
    | .breakStmt => .exitPath
    | .continueStmt => .continuePath
    | .error => empty
  termination_by sizeOf v
  decreasing_by source_decreasing
end

/-- Visit written forms, recording where an enclosing source loop may qualify a Yul control. -/
def Action.collect (visit : Bool → Action → List α) (inLoop : Bool) (a : Action) : List α :=
  visit inLoop a ++ match a with
    | .seq xs | .choice xs => xs.flatMap (fun x => x.collect visit inLoop)
    | .loop i c b p => i.collect visit inLoop ++ c.collect visit inLoop ++
        b.collect visit true ++ p.collect visit inLoop
    | .block b => b.collect visit inLoop
    | .lambda _ _ b => b.collect visit false
    | _ => []
termination_by sizeOf a
decreasing_by all_goals simp_wf <;> decreasing_tactic

def Action.any (a : Action) (p : Action → Bool) : Bool :=
  !(a.collect (fun _ x => if p x then [()] else []) false).isEmpty

def actions (source : FunctionDecl) : Action := .seq (source.value.body.value.map (fun it => statement it.span it.value))

def contextFor (env : ProgramEnvironment) (sigs : ProgramSignatures) (f : ProgramFunctionSignature)
    (d : ProgramDeclaration) : Context :=
  {environment := env, signatures := sigs, scope := .ofDeclaration d f.typeParameterNames,
   typeParameters := f.scheme.parameters, assumptions := f.scheme.predicates}

end Solcore.Frontend.SourceChecks
