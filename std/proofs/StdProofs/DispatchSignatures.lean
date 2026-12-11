import StdProofs.Signatures
import StdProofs.EntryWire
import StdProofs.Layout
import StdProofs.Generic

/-! The spellings of std's dispatch at every shape: `SigString` at std's own types, tuples, sums,
arrays and methods, `ABITypeString`, `MethodFields` and `MethodElement`. Each command proves a
body's law at the types its packages name, so a method's signature has a law at any argument type
built from these shapes. A package `N` holds `N.bytes`, its spelling, and `N.member`, its trait
evidence; `N.law` is its body's law, and a `SigString` package also has `N.Call.law` for std's
`sigStr` at its type. `solcore_generic` gives registered `Generic` laws at a type's arguments;
`tupleFrom_law`, `contractFrom_law`, `methodFrom_law`, `fallbackFrom_law` and their `To` laws hold
at every type argument. -/
namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (discharge evidenceDictionary)

private def part (label : Ident) (suffix : Name) := mkIdentFrom label (label.getId ++ suffix)

/-- Register a spelling body of `impl` (its method `method`) at these types and members: the body
returns the string `bytes` for any proxy. With `call`, also std's `sigStr` at the package's type. -/
private def spelling (impl : Ident) (method : Name) (name base : Ident) (types members bytes : Term)
    (call : Bool := false) : CommandElabM Unit := do
  let member := part name `member
  elabCommand (← `(def $(part name `bytes) : Evm.Bytes := $bytes))
  elabCommand (← `(solcore_data $member : TraitEvidence := discharge $(part impl `signature) $types $members))
  elabCommand (← `(solcore_derive $(mkIdent (impl.getId ++ method ++ `definition)) as $name in $base
      at $types with evidenceDictionary $members
    | (proxy : Value) => [proxy] yields (.ok (.string $(part name `bytes))) leaving id))
  if call then
    elabCommand (← `(solcore_derive Sol.Std.dispatch.sigStr.definition as $(part name `Call) in $base
        at [($member).goal.subject] with evidenceDictionary [$member]
      | (proxy : Value) => [proxy] yields (.ok (.string $(part name `bytes))) leaving id))

private def dispatchImpl (s : String) : Ident := mkIdent (`Sol.Std.dispatch ++ Name.mkSimple s!"impl#{s}")
private def utf8 (s : String) : CommandElabM Term := `(($(Syntax.mkStrLit s)).toUTF8.data.toList)
private def baseOf (base : Option Ident) : Ident := base.getD (mkIdent ``Sol.Std.program)

/-- `SigString` of a `TupleValue`: the inner spelling in parentheses. -/
syntax "solcore_sig_tuple " ident " as " ident (" in " ident)? : command
/-- `SigString` of a `sum`: `sum(` the two spellings joined by a comma `)`. -/
syntax "solcore_sig_sum " ident ident " as " ident (" in " ident)? : command
/-- `SigString` of a calldata array or a memory `DynArray`, from the element's `ABITypeString`
package: the element's spelling and `[]`. -/
syntax "solcore_sig_calldata_array " ident " as " ident (" in " ident)? : command
syntax "solcore_sig_memory_array " ident " as " ident (" in " ident)? : command
/-- `SigString` of a type through its `Generic` representation (the default implementation):
the `Generic` impl at its type arguments, and the representation's `SigString` package. -/
syntax "solcore_sig_generic " ident " at " term " using " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_sig_tuple $inner as $name $[in $base]?) => do
    let a := part inner `member
    spelling (dispatchImpl "SigString<TupleValue($0)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `([40] ++ $(part inner `bytes) ++ [41])) true
  | `(solcore_sig_sum $left $right as $name $[in $base]?) => do
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "SigString<sum($0,$1)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(← utf8 "sum(") ++ $(part left `bytes) ++ [44] ++ $(part right `bytes) ++ [41])) true
  | `(solcore_sig_calldata_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "SigString<calldata(array($0))>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93])) true
  | `(solcore_sig_memory_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "SigString<memory(DynArray($0))>") `sigStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93])) true
  | `(solcore_sig_generic $generic at $types using $rep as $name $[in $base]?) => do
    let g := part name `generic
    elabCommand (← `(solcore_data $g : TraitEvidence := discharge $(part generic `signature) $types []))
    let r := part rep `member
    spelling (dispatchImpl "SigString<$0>") `sigStr name (baseOf base)
      (← `([($g).goal.subject, ($r).goal.subject])) (← `([$g, $r])) (part rep `bytes) true

/-- `ABITypeString` of a type through its `SigString` package (the default implementation). -/
syntax "solcore_type_leaf " ident " as " ident (" in " ident)? : command
/-- `ABITypeString` of the unit, `()`. -/
syntax "solcore_type_unit " " as " ident (" in " ident)? : command
/-- `ABITypeString` of a pair, from the components' `SigString` packages: the pair's spelling in
parentheses. The pair's `SigString` law is `N.Pair`. -/
syntax "solcore_type_pair " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_type_leaf $sig as $name $[in $base]?) => do
    let a := part sig `member
    spelling (dispatchImpl "ABITypeString<$0>") `typeStr name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (part sig `bytes)
  | `(solcore_type_unit as $name $[in $base]?) => do
    spelling (dispatchImpl "ABITypeString<()>") `typeStr name (baseOf base) (← `([])) (← `([])) (← utf8 "()")
  | `(solcore_type_pair $left $right as $name $[in $base]?) => do
    let pair := part name `Pair
    elabCommand (← `(solcore_sig_pair $left $right as $pair $[in $base]?))
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "ABITypeString<($0,$1)>") `typeStr name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b])) (← `([40] ++ $(part pair `bytes) ++ [41]))

/-- `MethodFields` of a `sum`, from the alternatives' `MethodFields` packages. -/
syntax "solcore_fields_sum " ident ident " as " ident (" in " ident)? : command
/-- `MethodFields` of a calldata array or a memory `DynArray`, from the element's `MethodElement`
package: the element's spelling and `[]`. -/
syntax "solcore_fields_calldata_array " ident " as " ident (" in " ident)? : command
syntax "solcore_fields_memory_array " ident " as " ident (" in " ident)? : command
/-- `MethodElement` of a type through its `MethodFields` package (the default implementation). -/
syntax "solcore_element_leaf " ident " as " ident (" in " ident)? : command
/-- `MethodElement` of the unit, `()`. -/
syntax "solcore_element_unit " " as " ident (" in " ident)? : command
/-- `MethodElement` of a pair, from the components' `MethodFields` packages: the pair's
`MethodFields` spelling in parentheses. The pair's `MethodFields` law is `N.Pair`. -/
syntax "solcore_element_pair " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_sum $left $right as $name $[in $base]?) => do
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "MethodFields<sum($0,$1)>") `methodFields name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b]))
      (← `($(← utf8 "sum(") ++ $(part left `bytes) ++ [44] ++ $(part right `bytes) ++ [41]))
  | `(solcore_fields_calldata_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "MethodFields<calldata(array($0))>") `methodFields name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93]))
  | `(solcore_fields_memory_array $elem as $name $[in $base]?) => do
    let a := part elem `member
    spelling (dispatchImpl "MethodFields<memory(DynArray($0))>") `methodFields name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (← `($(part elem `bytes) ++ [91, 93]))
  | `(solcore_element_leaf $fields as $name $[in $base]?) => do
    let a := part fields `member
    spelling (dispatchImpl "MethodElement<$0>") `methodElement name (baseOf base)
      (← `([($a).goal.subject])) (← `([$a])) (part fields `bytes)
  | `(solcore_element_unit as $name $[in $base]?) => do
    spelling (dispatchImpl "MethodElement<()>") `methodElement name (baseOf base) (← `([])) (← `([]))
      (← utf8 "()")
  | `(solcore_element_pair $left $right as $name $[in $base]?) => do
    let pair := part name `Pair
    elabCommand (← `(solcore_fields_pair $left $right as $pair $[in $base]?))
    let a := part left `member
    let b := part right `member
    spelling (dispatchImpl "MethodElement<($0,$1)>") `methodElement name (baseOf base)
      (← `([($a).goal.subject, ($b).goal.subject])) (← `([$a, $b])) (← `([40] ++ $(part pair `bytes) ++ [41]))

/-- `SigString` of a method: its name's spelling, then its arguments' `MethodFields` spelling in
parentheses. The packages are the name's `SigString`, the arguments' `MethodFields` and the
results' `SigString`; then the payability and the function's type. The function's `invokable`
evidence is `with`'s, by default the one of a function from the arguments to the results. -/
syntax "solcore_sig_method " ident ident ident " as " ident (" in " ident)? " at " "[" term ", " term "]"
  (" with " term)? : command

elab_rules : command
  | `(solcore_sig_method $n $args $rets as $name $[in $base]? at [$pay, $fn] $[with $ev]?) => do
    let a := part n `member
    let b := part args `member
    let c := part rets `member
    let call ← match ev with
      | some ev => pure ev
      | none => `(discharge Sol.Prelude.invokable1.signature [($b).goal.subject, ($c).goal.subject] [])
    spelling (dispatchImpl "SigString<Method($0,$4,$2,$3,$1)>") `sigStr name (baseOf base)
      (← `([($a).goal.subject, $fn, ($b).goal.subject, ($c).goal.subject, $pay])) (← `([$call, $a, $b, $c]))
      (← `($(part n `bytes) ++ [40] ++ $(part args `bytes) ++ [41])) true

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- Laws of the `Generic` impl the compiler derives for a one-constructor data type `X` at type
arguments: `N.From.law`, `from` of the constructor's value is its fields nested in pairs to the
right (one field alone), and `N.To.law`, `to` of that is the constructor's value, for any field
values. `N.C` is the constructor's value from its fields. -/
syntax "solcore_generic " ident " at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_generic $x at $types as $name $[in $base]?) => do
    let base := baseOf base
    let sig := mkIdent (x.getId ++ `signature)
    let params ← loadedList (← `(($sig).parameters))
    let args ← loadedList (← `(($types : List TypeSystem.Ty)))
    unless params.size == args.size do
      throwErrorAt types "{x} has {params.size} type parameters, and {args.size} type arguments are given"
    let rows ← loadedList (← `(($sig).constructors.map fun c => c.payloadTypes))
    let #[row] := rows | throwErrorAt x "{x} has {rows.size} constructors, and the command takes one"
    let some tys ← liftTermElabM (getListLit? row) | throwErrorAt x "expected the fields of {x}"
    let tys := tys.map (substituteParameters params args)
    let id := mkIdent (x.getId ++ `id)
    let head := mkApp (mkConst ``TypeSystem.Ty.constructor)
      (mkApp (mkConst ``TypeSystem.TypeConstructorId.declaration) (mkConst (x.getId ++ `id)))
    let T ← termOf (args.foldl (mkApp2 (mkConst ``TypeSystem.Ty.application)) head)
    let substitution ← (params.zip args).mapM fun (p, a) => do `(($(← termOf p), $(← termOf a)))
    let fs := (List.range tys.size).toArray.map fun j => mkIdent (Name.mkSimple s!"f{j}")
    let value ← `(Value.constructed ⟨⟨$id, 0⟩, [$substitution,*], [$(← tys.mapM termOf),*], $T⟩ [$fs,*])
    let some last := fs.back? | throwErrorAt x "{x}'s constructor has no fields"
    let rep ← fs.pop.foldrM (fun f acc => `(Value.product $f $acc)) (← `($last:ident))
    let type ← fs.foldrM (fun _ acc => `(Value → $acc)) (← `(Value))
    elabCommand (← `(solcore_data $(part name `C) : $type := fun $fs* => $value))
    let typesArg := if args.isEmpty then none else some types
    let to := part name `To
    let «from» := part name `From
    let impl (m : Name) := mkIdent (x.getId ++ `«impl#Generic» ++ m ++ `definition)
    elabCommand (← `(solcore_prepare $(impl `to):ident as $to in $base $[at $typesArg]?))
    elabCommand (← `(solcore_prepare $(impl `from):ident as $«from» in $base $[at $typesArg]?))
    let binders ← fs.mapM fun f => `(bracketedBinder| ($f : Value))
    elabCommand (← `(@[solcore_law] theorem $(part «from» `law) {p : Program} (ext : Program.Extends $base p)
        $binders* (h : Heap) : CallOutcome (invokeBody p ($(part «from» `body) p) $(part «from» `evidence)
          [$value]) h (.ok $rep) h.evm := by solcore_run $«from»:ident))
    elabCommand (← `(@[solcore_law] theorem $(part to `law) {p : Program} (ext : Program.Extends $base p)
        $binders* (h : Heap) : CallOutcome (invokeBody p ($(part to `body) p) $(part to `evidence)
          [$rep]) h (.ok $value) h.evm := by solcore_run $to:ident))

/-! std's own scalar types: `SigString`, and the defaults `ABITypeString`, `MethodFields` and
`MethodElement` through it. `uint256`'s, `address`'s, `bool`'s and the unit's `SigString` are
`Entry.SigUint`, `SigAddress`, `SigBool` and `SigUnit`, and their `MethodFields` are
`Entry.FieldsUint`, `FieldsAddress`, `FieldsBool` and `FieldsUnit`. -/

solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bytes32>» as SigBytes32 := "bytes32"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<bytes4>» as SigBytes4 := "bytes4"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<memory(string)>» as SigMemString := "string"
solcore_sig_leaf Sol.Std.dispatch.«impl#SigString<memory(bytes)>» as SigMemBytes := "bytes"

solcore_fields_leaf SigBytes32 as FieldsBytes32
solcore_fields_leaf SigBytes4 as FieldsBytes4
solcore_fields_leaf SigMemString as FieldsMemString
solcore_fields_leaf SigMemBytes as FieldsMemBytes

section
open Entry
solcore_type_leaf SigUint as TypeStrUint
solcore_type_leaf SigBytes32 as TypeStrBytes32
solcore_type_leaf SigBytes4 as TypeStrBytes4
solcore_type_leaf SigAddress as TypeStrAddress
solcore_type_leaf SigBool as TypeStrBool
solcore_type_leaf SigMemString as TypeStrMemString
solcore_type_leaf SigMemBytes as TypeStrMemBytes
solcore_type_unit as TypeStrUnit

solcore_element_leaf FieldsUint as ElementUint
solcore_element_leaf FieldsBytes32 as ElementBytes32
solcore_element_leaf FieldsBytes4 as ElementBytes4
solcore_element_leaf FieldsAddress as ElementAddress
solcore_element_leaf FieldsBool as ElementBool
solcore_element_leaf FieldsMemString as ElementMemString
solcore_element_leaf FieldsMemBytes as ElementMemBytes
solcore_element_unit as ElementUnit

/-! One instance of each composite shape at std's own types; a project runs the commands at its
own. -/

solcore_sig_pair SigUint SigBytes32 as SigUintBytes32
solcore_sig_tuple SigUintBytes32 as SigTupleUintBytes32
solcore_sig_sum SigUint SigBool as SigSumUintBool
solcore_type_pair SigAddress SigUint as TypeStrAddressUint
solcore_sig_calldata_array TypeStrUint as SigUintCalldataArray
solcore_sig_memory_array TypeStrAddressUint as SigPairMemoryArray
solcore_fields_sum FieldsUint FieldsBool as FieldsSumUintBool
solcore_element_pair FieldsUint FieldsBool as ElementUintBool
solcore_fields_calldata_array ElementUintBool as FieldsPairCalldataArray
solcore_fields_memory_array ElementUint as FieldsUintMemoryArray
solcore_sig_method SigBool FieldsAddressBool SigBool as SigMethodBool
  at [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .function (.product addressTy .bool) .bool]
end

/-- A tuple's elements are spelled in parentheses after an array's `[]`. -/
example : SigPairMemoryArray.bytes = "(address,uint256)[]".toUTF8.data.toList := by decide +kernel
example : FieldsPairCalldataArray.bytes = "(uint256,bool)[]".toUTF8.data.toList := by decide +kernel
example : SigSumUintBool.bytes = "sum(uint256,bool)".toUTF8.data.toList := by decide +kernel
example : SigMethodBool.bytes = "bool(address,bool)".toUTF8.data.toList := by decide +kernel

/-! `Generic` of dispatch's data types, and `SigString` through it at `Contract`, the one of them
without its own `SigString`. -/

solcore_generic Sol.Std.dispatch.TupleValue at [uintTy] as GenericTupleValue
solcore_generic Sol.Std.dispatch.Contract at [TypeSystem.Ty.unit, uintTy] as GenericContract
solcore_generic Sol.Std.dispatch.Method at [.bool, TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [],
  uintTy, .bool, .function uintTy .bool] as GenericMethod
solcore_generic Sol.Std.dispatch.Fallback at [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [],
  .unit, .unit, .function .unit .unit] as GenericFallback

section
open Entry
solcore_sig_pair SigUint SigBool as SigUintBool
solcore_sig_generic Sol.Std.dispatch.Contract.«impl#Generic» at [uintTy, .bool] using SigUintBool as SigContract
end

example : SigContract.bytes = "uint256,bool".toUTF8.data.toList := by decide +kernel

/-! dispatch's data types' `Generic` at every type argument, beside `Generic`'s laws at every admitted
type. The premises are the static checks the evaluator makes on the body's input, on its
pattern's binders and on the constructor it builds; each is `rfl` at closed types over any
extension of std. -/

/-- A pattern's binders are admitted after the body's inputs, as `InputsAdmitted` for its inputs. -/
abbrev BindersAdmitted (body : BodyInstance) (binders : List TypedBinder) :=
  extendBinders? body.source.owner (inputContext body) binders =
    some (binders.foldl (fun ctx b => ctx.withLocal b.id b.scheme b.schemeRequirements) (inputContext body))

/-- A constructor is admitted where a pattern's binders are, as the evaluator checks it there. -/
abbrev ConstructorAdmitted (body : BodyInstance) (binders : List TypedBinder) (ctor : DataConstructorInstantiation) :=
  constructorInstantiationValid
    (binders.foldl (fun ctx b => ctx.withLocal b.id b.scheme b.schemeRequirements) (inputContext body)) ctor = true

local notation "tvImpl" => Sol.Std.dispatch.TupleValue.«impl#Generic».id

-- The binder `f0 : t` of `TupleValue`'s generic conversions.
solcore_data tupleFields : TypeSystem.Ty → List TypedBinder := fun t =>
  [{ id := ⟨tvImpl, 1⟩, name := "f0", scheme := .mono t }]

solcore_data tupleFromBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.TupleValue.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«from».signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«from».definition⟩ [(⟨tvImpl, 0⟩, t)]

-- The value `TupleValue(v)` at `TupleValue<t>`.
solcore_data tupleValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    .application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t⟩ [v]

/-- `TupleValue`'s `Generic.from` at every type: its field. -/
theorem tupleFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (tupleFromBody p t)) (fields : BindersAdmitted (tupleFromBody p t) (tupleFields t))
    (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleFromBody p t) [] [tupleValue t v]) h (.ok v) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := tupleFromBody p t
  let x : TypedBinder := { id := ⟨tvImpl, 0⟩, name := "x", scheme := .mono (.application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t) }
  let payload : TypedBinder := { id := ⟨tvImpl, 1⟩, name := "f0", scheme := .mono t }
  let stmt (i : Nat) : StatementId := ⟨⟨tvImpl, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨tvImpl, i⟩⟩
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩,
    [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t], x.scheme.body⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.constructor Load.emptySpan none [] "TupleValue" 1, x.scheme.body, .constructor ctor [.binder payload], []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨tvImpl, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := x.scheme.body, form := .reference "x" (.local x.id) } := rfl
  have rhs : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := t, form := .reference "f0" (.local payload.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 1 := rfl
  have matched : selectCase? ctx (tupleValue t v) m.cases m.defaultBody =
      some (.arm [stmt 2] [(payload, v)]) := by
    change (selectCase? ctx (tupleValue t v) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, ctor, matchPatternResolutionInstructions,
      matchValues, matchHead, instantiationsAgree, x, TypeSystem.Scheme.mono]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := fields
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup rhs, solcore_eval]

solcore_data tupleToBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.TupleValue.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«to».signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«to».definition⟩ [(⟨tvImpl, 0⟩, t)]

-- `TupleValue`'s constructor at `TupleValue<t>`.
solcore_data tupleConstructor : TypeSystem.Ty → DataConstructorInstantiation := fun t =>
  ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    .application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t⟩

/-- `TupleValue`'s `Generic.to` at every type: the value holding its argument. -/
theorem tupleTo_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (tupleToBody p t)) (fields : BindersAdmitted (tupleToBody p t) (tupleFields t))
    (ctorValid : ConstructorAdmitted (tupleToBody p t) (tupleFields t) (tupleConstructor t))
    (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleToBody p t) [] [v]) h (.ok (tupleValue t v)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := tupleToBody p t
  let x : TypedBinder := { id := ⟨tvImpl, 0⟩, name := "x", scheme := .mono t }
  let payload : TypedBinder := { id := ⟨tvImpl, 1⟩, name := "f0", scheme := .mono t }
  let stmt (i : Nat) : StatementId := ⟨⟨tvImpl, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨tvImpl, i⟩⟩
  let tvTy : TypeSystem.Ty := .application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩,
    [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t], tvTy⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.binder Load.emptySpan "f0", t, .binder payload, []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨tvImpl, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := t, form := .reference "x" (.local x.id) } := rfl
  have built : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := tvTy, form := .constructor ctor [expr 4] } := rfl
  have arg : body.source.lookupExpression? (expr 4) =
      some { id := expr 4, span := Load.emptySpan, type := t, form := .reference "f0" (.local payload.id) } := rfl
  let ctx := inputContext body
  have matched : selectCase? ctx v m.cases m.defaultBody = some (.arm [stmt 2] [(payload, v)]) := by
    change (selectCase? ctx v [arm] none) = _
    have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 0 := rfl
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, matchPatternResolutionInstructions, matchValues, matchHead]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := fields
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  have checked : constructorInstantiationValid (ctx.withLocal payload.id payload.scheme payload.schemeRequirements)
      ctor = true := ctorValid
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup built, evalExpression_of_lookup arg, solcore_eval,
    checked, tupleValue, ctor, tvTy]

example {p : Program} (ext : Sol.Std.program.Extends p) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleFromBody p uintTy) [] [tupleValue uintTy v]) h (.ok v) h.evm :=
  by obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact tupleFrom_law ext uintTy rfl rfl v h
example {p : Program} (ext : Sol.Std.program.Extends p) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleToBody p uintTy) [] [v]) h (.ok (tupleValue uintTy v)) h.evm :=
  by obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact tupleTo_law ext uintTy rfl rfl rfl v h

-- `Contract`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data contractConstructor : TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b =>
  ⟨⟨Sol.Std.dispatch.Contract.id, 0⟩, [(⟨Sol.Std.dispatch.Contract.id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.id, 1⟩, b)], [a, b], (.application (.application (.constructor (.declaration Sol.Std.dispatch.Contract.id)) a) b)⟩
solcore_data contractValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value := fun a b v0 v1 =>
  .constructed (contractConstructor a b) [v0, v1]
solcore_data contractFields : TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b =>
  [{ id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono a }, { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono b }]

solcore_data contractFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Contract.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, b)]

/-- `Contract`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem contractFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty)
    (valid : InputsAdmitted (contractFromBody p a b)) (fields : BindersAdmitted (contractFromBody p a b) (contractFields a b))
    (v0 v1 : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractFromBody p a b) [] [contractValue a b v0 v1]) h (.ok (.product v0 v1)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := contractFromBody p a b
  let ty : TypeSystem.Ty := (.application (.application (.constructor (.declaration Sol.Std.dispatch.Contract.id)) a) b)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, name := "x", scheme := .mono ty }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono a }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono b }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Contract.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Contract.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.constructor Load.emptySpan none [] "Contract" 2, ty, .constructor (contractConstructor a b) [.binder f0, .binder f1], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 3⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := ty, form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := (.product a b), form := .tuple [expr 4, expr 5] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := a, form := .reference "f0" (.local f0.id) } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := b, form := .reference "f1" (.local f1.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 2 := rfl
  have matched : selectCase? ctx (contractValue a b v0 v1) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1)]) := by
    change (selectCase? ctx (contractValue a b v0 v1) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, contractConstructor, matchPatternResolutionInstructions, matchValues, matchHead, instantiationsAgree]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1] = some ((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements) at fields
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e4, evalExpression_of_lookup e5,
    d10, solcore_eval]

solcore_data contractToBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Contract.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, b)]

/-- `Contract`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem contractTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty)
    (valid : InputsAdmitted (contractToBody p a b)) (fields : BindersAdmitted (contractToBody p a b) (contractFields a b))
    (built : ConstructorAdmitted (contractToBody p a b) (contractFields a b) (contractConstructor a b))
    (v0 v1 : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractToBody p a b) [] [(.product v0 v1)]) h (.ok (contractValue a b v0 v1)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := contractToBody p a b
  let ty : TypeSystem.Ty := (.application (.application (.constructor (.declaration Sol.Std.dispatch.Contract.id)) a) b)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, name := "x", scheme := .mono (.product a b) }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono a }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono b }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Contract.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Contract.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.tuple Load.emptySpan 2, (.product a b), .tuple [.binder f0, .binder f1], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 3⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := (.product a b), form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := ty, form := .constructor (contractConstructor a b) [expr 4, expr 5] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := a, form := .reference "f0" (.local f0.id) } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := b, form := .reference "f1" (.local f1.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 2 := rfl
  have matched : selectCase? ctx (.product v0 v1) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1)]) := by
    change (selectCase? ctx (.product v0 v1) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, matchPatternResolutionInstructions, matchValues, matchHead, unpackValues]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1] = some ((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements) at fields
  change constructorInstantiationValid ((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements) (contractConstructor a b) = true at built
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e4, evalExpression_of_lookup e5,
    d10, solcore_eval, built, contractValue]

-- `Method`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data methodConstructor : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b c d e =>
  ⟨⟨Sol.Std.dispatch.Method.id, 0⟩, [(⟨Sol.Std.dispatch.Method.id, 0⟩, a), (⟨Sol.Std.dispatch.Method.id, 1⟩, b), (⟨Sol.Std.dispatch.Method.id, 2⟩, c), (⟨Sol.Std.dispatch.Method.id, 3⟩, d), (⟨Sol.Std.dispatch.Method.id, 4⟩, e)], [(.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d), e], (.application (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Method.id)) a) b) c) d) e)⟩
solcore_data methodValue : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value → Value → Value → Value := fun a b c d e v0 v1 v2 v3 v4 =>
  .constructed (methodConstructor a b c d e) [v0, v1, v2, v3, v4]
solcore_data methodFields : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b c d e =>
  [{ id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 5⟩, name := "f4", scheme := .mono e }]

solcore_data methodFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d e =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Method.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Method.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Method.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, d), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, e)]

/-- `Method`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem methodFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty) (e : TypeSystem.Ty)
    (valid : InputsAdmitted (methodFromBody p a b c d e)) (fields : BindersAdmitted (methodFromBody p a b c d e) (methodFields a b c d e))
    (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    CallOutcome (invokeBody p (methodFromBody p a b c d e) [] [methodValue a b c d e v0 v1 v2 v3 v4]) h (.ok (.product v0 (.product v1 (.product v2 (.product v3 v4))))) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := methodFromBody p a b c d e
  let ty : TypeSystem.Ty := (.application (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Method.id)) a) b) c) d) e)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, name := "x", scheme := .mono ty }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }
  let f2 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }
  let f3 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) }
  let f4 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 5⟩, name := "f4", scheme := .mono e }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Method.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Method.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.constructor Load.emptySpan none [] "Method" 5, ty, .constructor (methodConstructor a b c d e) [.binder f0, .binder f1, .binder f2, .binder f3, .binder f4], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 6⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := ty, form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e)))), form := .tuple [expr 4, expr 5] } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e))), form := .tuple [expr 6, expr 7] } := rfl
  have e7 : body.source.lookupExpression? (expr 7) = some { id := expr 7, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e)), form := .tuple [expr 8, expr 9] } := rfl
  have e9 : body.source.lookupExpression? (expr 9) = some { id := expr 9, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e), form := .tuple [expr 10, expr 11] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), form := .reference "f0" (.local f0.id) } := rfl
  have e6 : body.source.lookupExpression? (expr 6) = some { id := expr 6, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), form := .reference "f1" (.local f1.id) } := rfl
  have e8 : body.source.lookupExpression? (expr 8) = some { id := expr 8, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), form := .reference "f2" (.local f2.id) } := rfl
  have e10 : body.source.lookupExpression? (expr 10) = some { id := expr 10, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d), form := .reference "f3" (.local f3.id) } := rfl
  have e11 : body.source.lookupExpression? (expr 11) = some { id := expr 11, span := Load.emptySpan, type := e, form := .reference "f4" (.local f4.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 5 := rfl
  have matched : selectCase? ctx (methodValue a b c d e v0 v1 v2 v3 v4) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1), (f2, v2), (f3, v3), (f4, v4)]) := by
    change (selectCase? ctx (methodValue a b c d e v0 v1 v2 v3 v4) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, methodConstructor, matchPatternResolutionInstructions, matchValues, matchHead, instantiationsAgree]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  have d20 : f2.id = f0.id ↔ False := by simp [f2, f0]
  have d21 : f2.id = f1.id ↔ False := by simp [f2, f1]
  have d30 : f3.id = f0.id ↔ False := by simp [f3, f0]
  have d31 : f3.id = f1.id ↔ False := by simp [f3, f1]
  have d32 : f3.id = f2.id ↔ False := by simp [f3, f2]
  have d40 : f4.id = f0.id ↔ False := by simp [f4, f0]
  have d41 : f4.id = f1.id ↔ False := by simp [f4, f1]
  have d42 : f4.id = f2.id ↔ False := by simp [f4, f2]
  have d43 : f4.id = f3.id ↔ False := by simp [f4, f3]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1, f2, f3, f4] = some (((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements).withLocal f4.id f4.scheme f4.schemeRequirements) at fields
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e5, evalExpression_of_lookup e7, evalExpression_of_lookup e9, evalExpression_of_lookup e4, evalExpression_of_lookup e6, evalExpression_of_lookup e8, evalExpression_of_lookup e10, evalExpression_of_lookup e11,
    d10, d20, d21, d30, d31, d32, d40, d41, d42, d43, solcore_eval]

solcore_data methodToBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d e =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Method.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Method.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Method.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, d), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, e)]

/-- `Method`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem methodTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty) (e : TypeSystem.Ty)
    (valid : InputsAdmitted (methodToBody p a b c d e)) (fields : BindersAdmitted (methodToBody p a b c d e) (methodFields a b c d e))
    (built : ConstructorAdmitted (methodToBody p a b c d e) (methodFields a b c d e) (methodConstructor a b c d e))
    (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    CallOutcome (invokeBody p (methodToBody p a b c d e) [] [(.product v0 (.product v1 (.product v2 (.product v3 v4))))]) h (.ok (methodValue a b c d e v0 v1 v2 v3 v4)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := methodToBody p a b c d e
  let ty : TypeSystem.Ty := (.application (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Method.id)) a) b) c) d) e)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, name := "x", scheme := .mono (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e)))) }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }
  let f2 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }
  let f3 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) }
  let f4 : TypedBinder := { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 5⟩, name := "f4", scheme := .mono e }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Method.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Method.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.tuple Load.emptySpan 2, (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e)))), .tuple [.binder f0, .tuple 2, .binder f1, .tuple 2, .binder f2, .tuple 2, .binder f3, .binder f4], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 6⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) e)))), form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := ty, form := .constructor (methodConstructor a b c d e) [expr 4, expr 5, expr 6, expr 7, expr 8] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), form := .reference "f0" (.local f0.id) } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), form := .reference "f1" (.local f1.id) } := rfl
  have e6 : body.source.lookupExpression? (expr 6) = some { id := expr 6, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), form := .reference "f2" (.local f2.id) } := rfl
  have e7 : body.source.lookupExpression? (expr 7) = some { id := expr 7, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d), form := .reference "f3" (.local f3.id) } := rfl
  have e8 : body.source.lookupExpression? (expr 8) = some { id := expr 8, span := Load.emptySpan, type := e, form := .reference "f4" (.local f4.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 2 := rfl
  have matched : selectCase? ctx (.product v0 (.product v1 (.product v2 (.product v3 v4)))) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1), (f2, v2), (f3, v3), (f4, v4)]) := by
    change (selectCase? ctx (.product v0 (.product v1 (.product v2 (.product v3 v4)))) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, matchPatternResolutionInstructions, matchValues, matchHead, unpackValues]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  have d20 : f2.id = f0.id ↔ False := by simp [f2, f0]
  have d21 : f2.id = f1.id ↔ False := by simp [f2, f1]
  have d30 : f3.id = f0.id ↔ False := by simp [f3, f0]
  have d31 : f3.id = f1.id ↔ False := by simp [f3, f1]
  have d32 : f3.id = f2.id ↔ False := by simp [f3, f2]
  have d40 : f4.id = f0.id ↔ False := by simp [f4, f0]
  have d41 : f4.id = f1.id ↔ False := by simp [f4, f1]
  have d42 : f4.id = f2.id ↔ False := by simp [f4, f2]
  have d43 : f4.id = f3.id ↔ False := by simp [f4, f3]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1, f2, f3, f4] = some (((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements).withLocal f4.id f4.scheme f4.schemeRequirements) at fields
  change constructorInstantiationValid (((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements).withLocal f4.id f4.scheme f4.schemeRequirements) (methodConstructor a b c d e) = true at built
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e4, evalExpression_of_lookup e5, evalExpression_of_lookup e6, evalExpression_of_lookup e7, evalExpression_of_lookup e8,
    d10, d20, d21, d30, d31, d32, d40, d41, d42, d43, solcore_eval, built, methodValue]

-- `Fallback`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data fallbackConstructor : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b c d =>
  ⟨⟨Sol.Std.dispatch.Fallback.id, 0⟩, [(⟨Sol.Std.dispatch.Fallback.id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.id, 3⟩, d)], [(.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), d], (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Fallback.id)) a) b) c) d)⟩
solcore_data fallbackValue : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value → Value → Value := fun a b c d v0 v1 v2 v3 =>
  .constructed (fallbackConstructor a b c d) [v0, v1, v2, v3]
solcore_data fallbackFields : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b c d =>
  [{ id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono d }]

solcore_data fallbackFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Fallback.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, d)]

/-- `Fallback`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem fallbackFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty)
    (valid : InputsAdmitted (fallbackFromBody p a b c d)) (fields : BindersAdmitted (fallbackFromBody p a b c d) (fallbackFields a b c d))
    (v0 v1 v2 v3 : Value) (h : Heap) :
    CallOutcome (invokeBody p (fallbackFromBody p a b c d) [] [fallbackValue a b c d v0 v1 v2 v3]) h (.ok (.product v0 (.product v1 (.product v2 v3)))) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := fallbackFromBody p a b c d
  let ty : TypeSystem.Ty := (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Fallback.id)) a) b) c) d)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, name := "x", scheme := .mono ty }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }
  let f2 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }
  let f3 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono d }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.constructor Load.emptySpan none [] "Fallback" 4, ty, .constructor (fallbackConstructor a b c d) [.binder f0, .binder f1, .binder f2, .binder f3], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 5⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := ty, form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d))), form := .tuple [expr 4, expr 5] } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d)), form := .tuple [expr 6, expr 7] } := rfl
  have e7 : body.source.lookupExpression? (expr 7) = some { id := expr 7, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d), form := .tuple [expr 8, expr 9] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), form := .reference "f0" (.local f0.id) } := rfl
  have e6 : body.source.lookupExpression? (expr 6) = some { id := expr 6, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), form := .reference "f1" (.local f1.id) } := rfl
  have e8 : body.source.lookupExpression? (expr 8) = some { id := expr 8, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), form := .reference "f2" (.local f2.id) } := rfl
  have e9 : body.source.lookupExpression? (expr 9) = some { id := expr 9, span := Load.emptySpan, type := d, form := .reference "f3" (.local f3.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 4 := rfl
  have matched : selectCase? ctx (fallbackValue a b c d v0 v1 v2 v3) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1), (f2, v2), (f3, v3)]) := by
    change (selectCase? ctx (fallbackValue a b c d v0 v1 v2 v3) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, fallbackConstructor, matchPatternResolutionInstructions, matchValues, matchHead, instantiationsAgree]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  have d20 : f2.id = f0.id ↔ False := by simp [f2, f0]
  have d21 : f2.id = f1.id ↔ False := by simp [f2, f1]
  have d30 : f3.id = f0.id ↔ False := by simp [f3, f0]
  have d31 : f3.id = f1.id ↔ False := by simp [f3, f1]
  have d32 : f3.id = f2.id ↔ False := by simp [f3, f2]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1, f2, f3] = some ((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements) at fields
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e5, evalExpression_of_lookup e7, evalExpression_of_lookup e4, evalExpression_of_lookup e6, evalExpression_of_lookup e8, evalExpression_of_lookup e9,
    d10, d20, d21, d30, d31, d32, solcore_eval]

solcore_data fallbackToBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Fallback.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, d)]

/-- `Fallback`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem fallbackTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty)
    (valid : InputsAdmitted (fallbackToBody p a b c d)) (fields : BindersAdmitted (fallbackToBody p a b c d) (fallbackFields a b c d))
    (built : ConstructorAdmitted (fallbackToBody p a b c d) (fallbackFields a b c d) (fallbackConstructor a b c d))
    (v0 v1 v2 v3 : Value) (h : Heap) :
    CallOutcome (invokeBody p (fallbackToBody p a b c d) [] [(.product v0 (.product v1 (.product v2 v3)))]) h (.ok (fallbackValue a b c d v0 v1 v2 v3)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := fallbackToBody p a b c d
  let ty : TypeSystem.Ty := (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Fallback.id)) a) b) c) d)
  let x : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, name := "x", scheme := .mono (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d))) }
  let f0 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }
  let f1 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }
  let f2 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }
  let f3 : TypedBinder := { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono d }
  let stmt (i : Nat) : StatementId := ⟨⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, i⟩⟩
  let arm : TypedMatchCase := { span := Load.emptySpan, pattern := ⟨.tuple Load.emptySpan 2, (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d))), .tuple [.binder f0, .tuple 2, .binder f1, .tuple 2, .binder f2, .binder f3], []⟩, body := [stmt 2] }
  let mr : MatchResolution := ⟨expr 1, ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 5⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith mr⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) = some { id := expr 1, span := Load.emptySpan, type := (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) (.product (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) d))), form := .reference "x" (.local x.id) } := rfl
  have e3 : body.source.lookupExpression? (expr 3) = some { id := expr 3, span := Load.emptySpan, type := ty, form := .constructor (fallbackConstructor a b c d) [expr 4, expr 5, expr 6, expr 7] } := rfl
  have e4 : body.source.lookupExpression? (expr 4) = some { id := expr 4, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), form := .reference "f0" (.local f0.id) } := rfl
  have e5 : body.source.lookupExpression? (expr 5) = some { id := expr 5, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), form := .reference "f1" (.local f1.id) } := rfl
  have e6 : body.source.lookupExpression? (expr 6) = some { id := expr 6, span := Load.emptySpan, type := (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), form := .reference "f2" (.local f2.id) } := rfl
  have e7 : body.source.lookupExpression? (expr 7) = some { id := expr 7, span := Load.emptySpan, type := d, form := .reference "f3" (.local f3.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 2 := rfl
  have matched : selectCase? ctx (.product v0 (.product v1 (.product v2 v3))) mr.cases mr.defaultBody = some (.arm [stmt 2] [(f0, v0), (f1, v1), (f2, v2), (f3, v3)]) := by
    change (selectCase? ctx (.product v0 (.product v1 (.product v2 v3))) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, matchPatternResolutionInstructions, matchValues, matchHead, unpackValues]
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : mr.scrutinee = expr 1 := rfl
  have d10 : f1.id = f0.id ↔ False := by simp [f1, f0]
  have d20 : f2.id = f0.id ↔ False := by simp [f2, f0]
  have d21 : f2.id = f1.id ↔ False := by simp [f2, f1]
  have d30 : f3.id = f0.id ↔ False := by simp [f3, f0]
  have d31 : f3.id = f1.id ↔ False := by simp [f3, f1]
  have d32 : f3.id = f2.id ↔ False := by simp [f3, f2]
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  change extendBinders? body.source.owner ctx [f0, f1, f2, f3] = some ((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements) at fields
  change constructorInstantiationValid ((((ctx.withLocal f0.id f0.scheme f0.schemeRequirements).withLocal f1.id f1.scheme f1.schemeRequirements).withLocal f2.id f2.scheme f2.schemeRequirements).withLocal f3.id f3.scheme f3.schemeRequirements) (fallbackConstructor a b c d) = true at built
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := mr) lhs, scrutinee, matched, fields, evalStatement_of_lookup ret,
    evalExpression_of_lookup lhs, evalExpression_of_lookup e3, evalExpression_of_lookup e4, evalExpression_of_lookup e5, evalExpression_of_lookup e6, evalExpression_of_lookup e7,
    d10, d20, d21, d30, d31, d32, solcore_eval, built, fallbackValue]

example {p : Program} (ext : Sol.Std.program.Extends p) (m f : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractToBody p uintTy .bool) [] [.product m f]) h
      (.ok (contractValue uintTy .bool m f)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact contractTo_law ext uintTy .bool rfl rfl rfl m f h
example {p : Program} (ext : Sol.Std.program.Extends p) (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    let args := [.bool, TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], uintTy, .bool, .function uintTy .bool]
    CallOutcome (invokeBody p (methodFromBody p args[0] args[1] args[2] args[3] args[4]) []
      [methodValue args[0] args[1] args[2] args[3] args[4] v0 v1 v2 v3 v4]) h
      (.ok (.product v0 (.product v1 (.product v2 (.product v3 v4))))) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact methodFrom_law ext _ _ _ _ _ rfl rfl v0 v1 v2 v3 v4 h
example {p : Program} (ext : Sol.Std.program.Extends p) (v0 v1 v2 v3 : Value) (h : Heap) :
    let args := [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .unit, .unit, .function .unit .unit]
    CallOutcome (invokeBody p (fallbackToBody p args[0] args[1] args[2] args[3]) []
      [.product v0 (.product v1 (.product v2 v3))]) h (.ok (fallbackValue args[0] args[1] args[2] args[3] v0 v1 v2 v3)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact fallbackTo_law ext _ _ _ _ rfl rfl rfl v0 v1 v2 v3 h

end Solcore.Prove.StdLaws
