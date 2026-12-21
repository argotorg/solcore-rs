import Solcore.Frontend.SourceChecks.Bindings
import Solcore.SourceSemantics.CaptureBinders

/-! Which binders in a checked body have `comptime` type. The Rust compiler gives an unannotated
binding the type it unifies with, including `comptime<T>`.

The Rust compiler's type inference keeps `comptime<T>` in types (`InferTy::Comptime`,
`crates/hir-ty/src/infer/table.rs`). A type variable takes the first type it is unified with,
`comptime<T>` included, while `comptime<T>` unified with another type unifies `T` with it and leaves
that type as it is. A binding whose final type is `comptime<T>` is of `comptime` type
(`inferred_let_origin`, `pattern_is_staged`), wherever in the body the unification that gave it that
type is: after `let q = 1; q = 2; takeStatic(q);` `q` is one, and its first assignment is refused
too.

Lean's inference keeps no `comptime<T>` in a type, so this module repeats that unification over the
typed body, on shapes that keep only what decides it: a type variable, `comptime<T>`, a product, a
data type's arguments, a function's parameter and result, and every other type as one `plain` shape.
It visits the body in the same order as the Rust compiler: statements and a statement's parts in
source order, a call's result against the expected type before its arguments, each argument against
its parameter, a conditional's branches and then the two together.

- A `let`'s binder takes its annotation's shape, else its initializer's. A pattern's names take the
  parts of the scrutinee's shape; every name under a scrutinee of `comptime` type is of `comptime`
  type, as in the Rust compiler's pattern inference.
- Like the Rust compiler, we give a numeric literal a fresh variable until its type defaults. An
  unbound variable is not of `comptime` type.
- A call of a function, a trait method or a data constructor instantiates its written signature
  with a fresh variable for each type parameter; a `comptime` parameter or result is
  `comptime<T>`. An operator is its trait's method: `+`, `-`, `*`, `/`, `%`, `&`, `^`, `|` and
  `~` take and give one type, a shift gives its left operand's, a comparison gives `bool`.
- A call of a function value, a local's or a lambda's, takes the value's result; its arguments
  are unified with the value's parameters, as one product.
- A field of a value of `comptime` type is of `comptime` type.
- A binder whose scheme Lean's inference generalized takes a copy of its shape at each reference,
  with fresh variables for those still unbound.
- An assignment unifies its place with its value when the place is a binder itself; a place under
  a field, an index or an element binds nothing. An assembly block binds nothing. -/
namespace Solcore.Frontend.SourceChecks.ComptimeStages
open Syntax SourceInference TypeSystem

/-- What decides whether a type is `comptime<T>`. -/
inductive Shape where
  | var (index : Nat)
  /-- A type whose parts are not followed: `word`, `bool`, an array, a mapping. -/
  | plain
  | staged (inner : Shape)
  | pair (first second : Shape)
  | data (id : Resolved.DeclarationId) (arguments : List Shape)
  | function (parameter result : Shape)
  deriving Inhabited

structure State where
  /-- Each variable's shape, once it is bound. -/
  values : Array (Option Shape) := #[]
  binders : List (Resolved.LocalId × Shape) := []
  /-- The binders whose scheme is generalized. -/
  generalized : List Resolved.LocalId := []
  /-- The lambdas' parameters. -/
  parameters : List Resolved.LocalId := []

abbrev M := StateM State

/-- The bound on the depth of the shapes walked. -/
private def depth : Nat := 64

private def fresh : M Shape :=
  modifyGet fun s => (.var s.values.size, { s with values := s.values.push none })

/-- `s`, its bound variables followed until one is unbound or it is no variable. -/
private def follow (values : Array (Option Shape)) : Nat → Shape → Shape
  | 0, s => s
  | fuel + 1, .var i => match values[i]? with
    | some (some s) => follow values fuel s
    | _ => .var i
  | _, s => s

private def resolve (s : Shape) : M Shape := do
  let st ← get
  pure (follow st.values (st.values.size + 1) s)

private def occurs (values : Array (Option Shape)) (i : Nat) : Nat → Shape → Bool
  | 0, _ => false
  | fuel + 1, s => match follow values (values.size + 1) s with
    | .var j => i == j
    | .staged inner => occurs values i fuel inner
    | .pair a b | .function a b => occurs values i fuel a || occurs values i fuel b
    | .data _ arguments => arguments.any (occurs values i fuel)
    | .plain => false

private def bindVar (i : Nat) (s : Shape) : M Unit :=
  modify fun st => if occurs st.values i depth s then st
    else { st with values := st.values.set! i (some s) }

/-- Unify as in the Rust compiler's `unify_inner`: a variable first, then the same constructors,
then `comptime<T>` on either side by its `T`. -/
private def unifyWith : Nat → Shape → Shape → M Unit
  | 0, _, _ => pure ()
  | fuel + 1, a, b => do
    match (← resolve a), (← resolve b) with
    | .var i, .var j => if i == j then pure () else bindVar i (.var j)
    | .var i, t | t, .var i => bindVar i t
    | .pair a₁ a₂, .pair b₁ b₂ | .function a₁ a₂, .function b₁ b₂ => do
      unifyWith fuel a₁ b₁
      unifyWith fuel a₂ b₂
    | .data i xs, .data j ys =>
      if decide (i = j) then (xs.zip ys).forM fun (x, y) => unifyWith fuel x y else pure ()
    | .staged x, .staged y => unifyWith fuel x y
    | .staged x, t | t, .staged x => unifyWith fuel x t
    | _, _ => pure ()

private def unify (a b : Shape) : M Unit := unifyWith depth a b

/-- `s` with each variable still unbound replaced by a fresh one, the same one at each of its
occurrences; `renamed` holds those replaced so far. -/
private def freshenWith : Nat → Shape → List (Nat × Shape) → M (Shape × List (Nat × Shape))
  | 0, s, renamed => pure (s, renamed)
  | fuel + 1, s, renamed => do
    match ← resolve s with
    | .var i => match renamed.find? (·.1 == i) with
      | some (_, v) => pure (v, renamed)
      | none => do
        let v ← fresh
        pure (v, (i, v) :: renamed)
    | .plain => pure (.plain, renamed)
    | .staged x => do
      let (x, renamed) ← freshenWith fuel x renamed
      pure (.staged x, renamed)
    | .pair a b => do
      let (a, renamed) ← freshenWith fuel a renamed
      let (b, renamed) ← freshenWith fuel b renamed
      pure (.pair a b, renamed)
    | .function a b => do
      let (a, renamed) ← freshenWith fuel a renamed
      let (b, renamed) ← freshenWith fuel b renamed
      pure (.function a b, renamed)
    | .data id arguments => do
      let mut out : Array Shape := #[]
      let mut renamed := renamed
      for a in arguments do
        let (a, r) ← freshenWith fuel a renamed
        out := out.push a
        renamed := r
      pure (.data id out.toList, renamed)

/-- `()` for none, a component itself for one, else right-nested pairs, as products nest. -/
private def product : List Shape → Shape
  | [] => .plain
  | [s] => s
  | s :: rest => .pair s (product rest)

/-- A type application's head and arguments. -/
private def spine : Ty → Ty × List Ty
  | .application f a => let (head, arguments) := spine f; (head, arguments ++ [a])
  | t => (t, [])

/-- The shape of a type, its type parameters at `parameters`' shapes. -/
private def ofTy (parameters : List (TypeParameterId × Shape)) : Nat → Ty → Shape
  | 0, _ => .plain
  | fuel + 1, t => match t with
    | .parameter id => ((parameters.find? fun p => decide (p.1 = id)).map (·.2)).getD .plain
    | .comptime inner => .staged (ofTy parameters fuel inner)
    | .product a b => .pair (ofTy parameters fuel a) (ofTy parameters fuel b)
    | .function a b => .function (ofTy parameters fuel a) (ofTy parameters fuel b)
    | .constructor (.declaration id) => .data id []
    | .application _ _ => match spine t with
      | (.constructor (.declaration id), arguments) =>
        .data id (arguments.map (ofTy parameters fuel))
      | _ => .plain
    | _ => .plain

private def parametersOf : Ty → List TypeParameterId
  | .parameter id => [id]
  | .application f a | .function f a | .product f a | .mapping f a =>
    parametersOf f ++ parametersOf a
  | .proxy t | .comptime t => parametersOf t
  | _ => []

/-- A fresh variable for each type parameter the types name. -/
private def instantiate (types : List Ty) : M (List (TypeParameterId × Shape)) := do
  let mut out : List (TypeParameterId × Shape) := []
  for id in types.flatMap parametersOf do
    unless out.any (fun p => decide (p.1 = id)) do
      out := out ++ [(id, ← fresh)]
  return out

/-- A callee's parameters and result, instantiated. -/
private def signature (parameters : List ProgramFunctionParameter) (results : List Ty)
    (resultComptime : Bool) : M (List Shape × Shape) := do
  let types ← instantiate (parameters.map (·.type) ++ results)
  let shapes := parameters.map fun p =>
    let s := ofTy types depth p.type
    if p.comptime then .staged s else s
  let result := product (results.map (ofTy types depth))
  return (shapes, if resultComptime then .staged result else result)

/-- Each written binder's annotation and whether it is marked `comptime`, by its name's span. -/
abbrev Annotations := List (SourceSpan × Option TypeExpr × Bool)

/-- The parameters', `let`s' and lambda parameters' annotations. -/
def annotationsOf (source : FunctionDecl) (tree : Action) : Annotations :=
  let parameters := source.value.signature.parameters.elements.filterMap fun p =>
    match p.value with
    | .typed marker name type => some (name.span, some type, marker.isSome)
    | .error => none
  parameters ++ tree.collect (fun _ a => match a with
    | .declare _ name type _ => [(name.span, type, false)]
    | .lambda _ ps _ => ps.filterMap fun p => match p.value with
      | .typed marker name type => some (name.span, some type, marker.isSome)
      | .inferred name => some (name.span, none, false)
      | .error => none
    | _ => []) false

private def bindLocal (binder : TypedBinder) (shape : Shape) : M Unit :=
  modify fun s => { s with
    binders := (binder.id, shape) :: s.binders
    generalized := if binder.scheme.quantified.isEmpty then s.generalized
      else binder.id :: s.generalized }

private def localShape (id : Resolved.LocalId) : M Shape := do
  let s ← get
  match s.binders.find? (·.1 == id) with
  | some (_, shape) =>
    if s.generalized.contains id then return (← freshenWith depth shape []).1
    else return shape
  | none => fresh

/-- The shape of a value of `comptime` type's part. -/
private def under (s : Shape) : M Shape := do
  match ← resolve s with
  | .staged _ => pure (.staged .plain)
  | _ => pure .plain

/-- The `n` components of a tuple pattern over a value of shape `s`: the last one is the rest of
the product. -/
private def components : Nat → Shape → Nat → M (List Shape)
  | 0, _, n => pure (List.replicate n .plain)
  | fuel + 1, s, n => do
    if n == 0 then return []
    if n == 1 then return [s]
    match ← resolve s with
    | .staged _ => pure (List.replicate n (.staged .plain))
    | .pair a b => do pure (a :: (← components fuel b (n - 1)))
    | .var _ => do
      let vs ← (List.range n).mapM fun _ => fresh
      unify s (product vs)
      pure vs
    | _ => pure (List.replicate n .plain)

/-- The instructions after the first pattern tree. -/
private def skipTree : Nat → List MatchPatternInstruction → List MatchPatternInstruction
  | 0, is => is
  | _, [] => []
  | fuel + 1, i :: rest => match i with
    | .constructor _ n | .tuple n => (List.range n).foldl (fun r _ => skipTree fuel r) rest
    | .uint256Word => skipTree fuel rest
    | _ => rest

/-- The number of pattern trees in the instructions. -/
private def treeCount : Nat → List MatchPatternInstruction → Nat
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, is => 1 + treeCount fuel (skipTree (is.length + 1) is)

section
variable (ctx : Context) (source : TypedSource) (annotations : Annotations)

private def functionSignature? (id : Resolved.DeclarationId) : Option ProgramFunctionSignature :=
  ctx.signatures.functions.find? (·.id == id)

private def methodSignature? (trait : Resolved.DeclarationId) (method : String) :
    Option ProgramTraitMethodSignature := do
  let t ← ctx.signatures.traits.find? (·.id == trait)
  t.methods.find? (·.name == method)

/-- A data constructor's result and payload, the data type's parameters at `arguments` or fresh. -/
private def constructorFields (id : ProgramDataConstructorId) (arguments : Option (List Shape)) :
    M (Shape × List Shape) :=
  match ctx.signatures.dataTypes.find? (·.id == id.dataType) with
  | none => pure (.plain, [])
  | some d => do
    let parameters ← match arguments with
      | some arguments => pure (d.parameters.zip arguments)
      | none => d.parameters.mapM fun p => do pure (p, ← fresh)
    let payload := ((d.constructors[id.constructorIndex]?).map (·.payloadTypes)).getD []
    pure (.data d.id (parameters.map (·.2)), payload.map (ofTy parameters depth))

/-- The fields a constructor pattern names in a value of shape `s`. -/
private def fieldsOf (s : Shape) (c : DataConstructorInstantiation) : M (List Shape) := do
  match ← resolve s with
  | .staged _ => do
    let (_, fields) ← constructorFields ctx c.constructor none
    pure (fields.map fun _ => .staged .plain)
  | .data id arguments =>
    if decide (id = c.constructor.dataType) then
      return (← constructorFields ctx c.constructor (some arguments)).2
    else return (← constructorFields ctx c.constructor none).2
  | r => do
    let (shape, fields) ← constructorFields ctx c.constructor none
    unify r shape
    pure fields

/-- Bind the names of the pattern trees at the head of the instructions to `shapes`, a tree
each; the instructions after them. -/
private def trees : Nat → List Shape → List MatchPatternInstruction →
    M (List MatchPatternInstruction)
  | 0, _, is => pure is
  | _, [], is => pure is
  | _, _, [] => pure []
  | fuel + 1, s :: ss, i :: rest => do
    let rest ← match i with
      | .binder b => do bindLocal b s; pure rest
      | .constructor c _ => do trees fuel (← fieldsOf ctx s c) rest
      | .tuple n => do trees fuel (← components depth s n) rest
      | .uint256Word => do trees fuel [← under s] rest
      | _ => pure rest
    trees fuel ss rest

private def pattern (s : Shape) : MatchPatternResolution → M Unit
  | .binder b => bindLocal b s
  | .constructor c arguments => do
    let _ ← trees ctx (2 * arguments.length + 2) (← fieldsOf ctx s c) arguments
  | .tuple elements => do
    let shapes ← components depth s (treeCount (elements.length + 1) elements)
    let _ ← trees ctx (2 * elements.length + 2) shapes elements
  | .uint256Word argument => do
    let _ ← trees ctx (2 * argument.length + 2) [← under s] argument
  | .integerLiteralVia _ _ p => do let _ ← trees ctx (2 * p.length + 2) [s] p
  | _ => pure ()

/-- A binder's written annotation's shape: `comptime<T>` when it is marked `comptime`. -/
private def written (binder : TypedBinder) : Option Shape := do
  let span ← binder.span
  let (_, type, marked) ← annotations.find? (·.1 == span)
  let type ← type
  let shape := ((resolveProgramTypeExpr ctx.environment ctx.scope type).toOption.map
    (ofTy [] depth)).getD .plain
  pure (if marked || binder.comptimeLocal then .staged shape else shape)

mutual
  private def expression (result : Shape) (fuel : Nat) (id : ExpressionId)
      (expected : Option Shape) : M Shape :=
    match fuel with
    | 0 => fresh
    | fuel + 1 => do
      let some node := source.lookupExpression? id | fresh
      let visit := fun (e : ExpressionId) (x : Option Shape) => expression result fuel e x
      let expect := fun (s : Shape) => match expected with
        | some e => unify e s
        | none => pure ()
      let call := fun (parameters : List Shape) (r : Shape) (arguments : List ExpressionId) => do
        expect r
        for (a, i) in arguments.zipIdx do
          let _ ← visit a parameters[i]?
        pure r
      -- A call of a function value, its arguments' shape the product of theirs.
      let indirect := fun (callee : ExpressionId) (arguments : M Shape) => do
        let f ← visit callee none
        let packed ← arguments
        match ← resolve f with
        | .function p r => do
          expect r
          unify p packed
          pure r
        | f => do
          let r ← fresh
          unify f (.function packed r)
          pure r
      let shape ← match node.form with
        | .literal (.string _) | .reference _ (.builtinFunction _)
        | .reference _ (.builtinBoolean _) | .proxy _ => pure .plain
        | .literal _ | .integerLiteral _ _ | .fromIntegerLiteral _ _ => fresh
        | .reference _ (.local b) => localShape b
        | .reference _ (.declaration i) =>
          match functionSignature? ctx i.declaration with
          | some s => do
            let (ps, r) ← signature s.parameters s.returnTypes s.returnComptime
            pure (.function (product ps) r)
          | none => pure .plain
        | .group inner => visit inner expected
        | .tuple es => do pure (product (← es.mapM (visit · none)))
        | .unary op x => match op with
          | .logicalNot => do
            let _ ← visit x (some .plain)
            pure .plain
          | _ => do
            let t ← fresh
            expect t
            let _ ← visit x (some t)
            pure t
        | .binary l op r => match op with
          | .logicalAnd | .logicalOr => do
            let _ ← visit l (some .plain)
            let _ ← visit r (some .plain)
            pure .plain
          | .less | .greater | .lessEqual | .greaterEqual | .equal | .notEqual => do
            let t ← fresh
            let _ ← visit l (some t)
            let _ ← visit r (some t)
            pure .plain
          | .shiftLeft | .shiftRight => do
            let t ← fresh
            expect t
            let _ ← visit l (some t)
            let _ ← visit r none
            pure t
          | _ => do
            let t ← fresh
            expect t
            let _ ← visit l (some t)
            let _ ← visit r (some t)
            pure t
        | .conditional c t e => do
          let _ ← visit c (some .plain)
          let a ← visit t expected
          let b ← visit e expected
          unify a b
          pure a
        | .lambda parameters _ body => do
          let mut shapes : List Shape := []
          for p in parameters do
            let s ← match written ctx annotations p with
              | some s => pure s
              | none => fresh
            bindLocal p s
            modify fun st => { st with parameters := p.id :: st.parameters }
            shapes := shapes ++ [s]
          let r ← fresh
          statements r fuel body
          pure (.function (product shapes) r)
        | .call callee arguments resolution => match resolution with
          | .declaration i => match functionSignature? ctx i.declaration with
            | some s => do
              let (ps, r) ← signature s.parameters s.returnTypes s.returnComptime
              call ps r arguments
            | none => call [] (if i.returnComptime then .staged .plain else .plain) arguments
          | .builtinFunction _ => call (arguments.map fun _ => .plain) .plain arguments
          | .indirect _ => indirect callee do pure (product (← arguments.mapM (visit · none)))
        -- The prelude writes a call of a local function value as the builtin `invoke` method on
        -- the value and its arguments, packed in a tuple unless there is one.
        | .methodCall trait "invoke" _ [callee, packed] =>
          if isBuiltinSumModule trait.moduleId then indirect callee (visit packed none) else
          match methodSignature? ctx trait "invoke" with
          | some m => do
            let (ps, r) ← signature m.parameters m.returnTypes m.returnComptime
            call ps r [callee, packed]
          | none => call [] .plain [callee, packed]
        | .methodCall trait method _ arguments => match methodSignature? ctx trait method with
          | some m => do
            let (ps, r) ← signature m.parameters m.returnTypes m.returnComptime
            call ps r arguments
          | none => call [] .plain arguments
        | .fromInteger argument _ => do
          let r ← fresh
          call [.staged .plain] r [argument]
        | .constructor i arguments => do
          let (r, payload) ← constructorFields ctx i.constructor none
          call payload r arguments
        | .member base _ index => do
          match ← resolve (← visit base none) with
          | .staged _ => pure (.staged .plain)
          | .data id arguments => do
            let (_, fields) ← constructorFields ctx ⟨id, 0⟩ (some arguments)
            pure (fields[index]?.getD .plain)
          | _ => pure .plain
        | .arrayLiteral _ es => do
          let t ← fresh
          for e in es do
            let _ ← visit e (some t)
          pure .plain
        | .arrayIndex b i | .elementRef b i => do
          let _ ← visit b none
          let _ ← visit i (some .plain)
          pure .plain
        | .newArray _ n => do
          let _ ← visit n (some .plain)
          pure .plain
        | .index b k | .memrefStore b k => do
          let _ ← visit b none
          let _ ← visit k none
          pure .plain
        | .arrayLength b | .memrefLoad b | .toArray _ b => do
          let _ ← visit b none
          pure .plain
        | .arraySlice b s e => do
          let _ ← visit b none
          for x in s.toList ++ e.toList do
            let _ ← visit x none
          pure .plain
        | .stringPrim _ es => do
          for e in es do
            let _ ← visit e none
          pure .plain
      expect shape
      pure shape
  termination_by fuel

  private def statement (result : Shape) (tail : Bool) (fuel : Nat) (id : StatementId) :
      M Unit :=
    match fuel with
    | 0 => pure ()
    | fuel + 1 => do
      let some node := source.lookupStatement? id | pure ()
      let visit := fun (e : ExpressionId) (x : Option Shape) => expression result fuel e x
      let body := fun (ss : List StatementId) => statements result fuel ss
      let item := fun (item : ForItemForm) => match item with
        | .letDecl binder initializer => do
          match written ctx annotations binder with
          | some s =>
            if let some e := initializer then
              let _ ← visit e (some s)
            bindLocal binder s
          | none =>
            let s ← match initializer with
              | some e => visit e none
              | none => fresh
            bindLocal binder s
        | .expression e => do
          let _ ← visit e none
        | .assignValue a op value => do
          for p in a.target.projections do
            match p with
            | .index k | .element k => do
              let _ ← visit k none
            | .member _ _ => pure ()
          let target ← if a.target.projections.isEmpty then localShape a.target.root else fresh
          if op == .equal then
            let _ ← visit value (some target)
          else
            let s ← visit value none
            unify target s
        | .assignBitNot _ => pure ()
      match node.form with
      | .letDecl binder initializer => item (.letDecl binder initializer)
      | .returnStmt (some e) => do
        let _ ← visit e (some result)
      | .returnStmt none => pure ()
      | .expression e semicolon => do
        let s ← visit e none
        if tail && !semicolon then unify result s
      | .assignValue a op value => item (.assignValue a op value)
      | .assignBitNot _ => pure ()
      | .ifThen c t e => do
        let _ ← visit c (some .plain)
        body t
        body (e.getD [])
      | .block b => body b
      | .matchWith r => do
        let s ← visit r.scrutinee none
        for c in r.cases do
          pattern ctx s c.pattern.resolution
          body c.body
        body (r.defaultBody.getD [])
      | .forLoop initializer c post b => do
        initializer.forM item
        let _ ← visit c (some .plain)
        body b
        post.forM item
      | .whileLoop c b => do
        let _ ← visit c (some .plain)
        body b
      | .breakStmt | .continueStmt | .assembly _ _ => pure ()
  termination_by fuel

  private def statements (result : Shape) (fuel : Nat) (ss : List StatementId) : M Unit :=
    match fuel with
    | 0 => pure ()
    | fuel + 1 => ss.zipIdx.forM fun (s, i) => statement result (i + 1 == ss.length) fuel s
  termination_by fuel
end

end

/-- The binders of the typed body that are of `comptime` type by their shape: the `let`s' and the
patterns' names. A lambda's parameter is of `comptime` type by its declaration only, as in the Rust
compiler's `check_lambda`. -/
def staged (ctx : Context) (source : FunctionDecl) (tree : Action) (typed : TypedSource) :
    List Resolved.LocalId :=
  let annotations := annotationsOf source tree
  let results := (source.value.signature.returnsClause.map (·.types.elements)).getD []
  let result := product (results.map fun t =>
    ((resolveProgramTypeExpr ctx.environment ctx.scope t).toOption.map (ofTy [] depth)).getD .plain)
  let fuel := 2 * typed.nodes.length + 2
  let run : M Unit := do
    for input in typed.inputs do
      bindLocal input ((written ctx annotations input).getD .plain)
    for (root, i) in typed.roots.zipIdx do
      let tail := i + 1 == typed.roots.length
      match root with
      | .statement s => statement ctx typed annotations result tail fuel s
      | .expression e => do
        let s ← expression ctx typed annotations result fuel e none
        if tail then unify result s
  let st := (run.run {}).2
  st.binders.filterMap fun (id, s) =>
    if st.parameters.contains id then none
    else match follow st.values (st.values.size + 1) s with
      | .staged _ => some id
      | _ => none

end Solcore.Frontend.SourceChecks.ComptimeStages
