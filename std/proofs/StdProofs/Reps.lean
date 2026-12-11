import StdProofs.Generic
import StdProofs.Instances
import StdProofs.Conversion
import StdProofs.Events

/-! `Typedef`'s `abs` and `rep`: the identity `abs` and the `rep` of `returndata<t>`, `array<t>` and
`mapping(k => v)` at every admitted type; `byte`, `CalldataWordReader` and the checking `bytes4`;
`abs` of the one-word references at a type (`solcore_word_abs`, beside `solcore_word_rep`); and
`ABITuple<t>` at a type (`solcore_abi_tuple`). -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (storageRef wrapped discharge)

set_option quotPrecheck false
local notation "Uint" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.uint256.id)
local notation "Addr" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.address.id)
local notation "B32" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes32.id)
local notation "boolTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.builtin TypeSystem.BuiltinType.bool)
local notation "bytesTy" => TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Std.std.bytes.id)

-- A `mapping(k => v)` value at slot `w`: `mapping`'s first parameter is the key.
solcore_data mappingRef : TypeSystem.Ty → TypeSystem.Ty → Word → Value := fun k v w =>
  .constructed ⟨⟨Sol.Std.std.mapping.id, 0⟩, [(⟨Sol.Std.std.mapping.id, 0⟩, k), (⟨Sol.Std.std.mapping.id, 1⟩, v)],
    [.word], mapType k v⟩ [.word w]

-- `ABITuple(v)` at payload type `t`.
solcore_data abiTuple : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.std.ABITuple.id, 0⟩, [(⟨Sol.Std.std.ABITuple.id, 0⟩, t)], [t],
    TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [t]⟩ [v]

local notation "identityImpl" => Sol.Std.std.«impl#Typedef<$0,$0>».id

solcore_data identityAbsBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<$0,$0>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<$0,$0>».abs.signature, Sol.Std.std.«impl#Typedef<$0,$0>».abs.definition⟩
    [(⟨identityImpl, 0⟩, t)]

/-- The identity implementation's `abs` returns its argument at every admitted type. -/
theorem identityAbs_law {p : Program} (_ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (identityAbsBody p t)) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (identityAbsBody p t) [] [v]) h (.ok v) h.evm := by
  let body := identityAbsBody p t
  let root : StatementId := ⟨⟨identityImpl, 0⟩⟩
  let id : ExpressionId := ⟨⟨identityImpl, 1⟩⟩
  let x : TypedBinder := { id := ⟨identityImpl, 0⟩, name := "x", scheme := .mono t }
  have inputs : body.source.inputs = [x] := rfl
  have ret : body.source.lookupStatement? root =
      some ⟨root, Load.emptySpan, _, .returnStmt (some id)⟩ := rfl
  have ref : body.source.lookupExpression? id =
      some { id, span := Load.emptySpan, type := t, form := .reference "x" (.local x.id) } := rfl
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [root]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last ret, evalStatement_of_lookup ret, evalExpression_of_lookup ref, solcore_eval]

local notation "repImpl_returndata" => Sol.Std.std.«impl#Typedef<returndata($0),word>».id

solcore_data returndataRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<returndata($0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<returndata($0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<returndata($0),word>».rep.definition⟩ [(⟨repImpl_returndata, 0⟩, t)]

/-- `Typedef.rep` of a `returndata<t>` returns its word at every admitted type. -/
theorem returndataRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (returndataRepBody p t)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (returndataRepBody p t) [] [storageRef Sol.Std.std.returndata.id t w]) h (.ok (.word w)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := returndataRepBody p t
  let x : TypedBinder := { id := ⟨repImpl_returndata, 0⟩, name := "x", scheme := .mono (TypeSystem.Ty.nominal Sol.Std.std.returndata.id [t]) }
  let payload : TypedBinder := { id := ⟨repImpl_returndata, 1⟩, name := "w", scheme := .mono .word }
  let stmt (i : Nat) : StatementId := ⟨⟨repImpl_returndata, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨repImpl_returndata, i⟩⟩
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.std.returndata.id, 0⟩,
    [(⟨Sol.Std.std.returndata.id, 0⟩, t)], [.word], x.scheme.body⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.constructor Load.emptySpan none [] "returndata" 1, x.scheme.body, .constructor ctor [.binder payload], []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨repImpl_returndata, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := x.scheme.body, form := .reference "x" (.local x.id) } := rfl
  have rhs : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := .word, form := .reference "w" (.local payload.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 1 := rfl
  have matched : selectCase? ctx (storageRef Sol.Std.std.returndata.id t w) m.cases m.defaultBody =
      some (.arm [stmt 2] [(payload, .word w)]) := by
    change (selectCase? ctx (storageRef Sol.Std.std.returndata.id t w) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, ctor, matchPatternResolutionInstructions,
      matchValues, matchHead, instantiationsAgree, storageRef, x, TypeSystem.Scheme.mono]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := rfl
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup rhs, solcore_eval]

local notation "repImpl_array" => Sol.Std.std.«impl#Typedef<array($0),word>».id

solcore_data arrayRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<array($0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<array($0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<array($0),word>».rep.definition⟩ [(⟨repImpl_array, 0⟩, t)]

/-- `Typedef.rep` of an `array<t>` returns its word at every admitted type. -/
theorem arrayRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (arrayRepBody p t)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (arrayRepBody p t) [] [storageRef Sol.Std.std.array.id t w]) h (.ok (.word w)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := arrayRepBody p t
  let x : TypedBinder := { id := ⟨repImpl_array, 0⟩, name := "x", scheme := .mono (TypeSystem.Ty.nominal Sol.Std.std.array.id [t]) }
  let payload : TypedBinder := { id := ⟨repImpl_array, 1⟩, name := "y", scheme := .mono .word }
  let stmt (i : Nat) : StatementId := ⟨⟨repImpl_array, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨repImpl_array, i⟩⟩
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.std.array.id, 0⟩,
    [(⟨Sol.Std.std.array.id, 0⟩, t)], [.word], x.scheme.body⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.constructor Load.emptySpan none [] "array" 1, x.scheme.body, .constructor ctor [.binder payload], []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨repImpl_array, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := x.scheme.body, form := .reference "x" (.local x.id) } := rfl
  have rhs : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := .word, form := .reference "y" (.local payload.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 1 := rfl
  have matched : selectCase? ctx (storageRef Sol.Std.std.array.id t w) m.cases m.defaultBody =
      some (.arm [stmt 2] [(payload, .word w)]) := by
    change (selectCase? ctx (storageRef Sol.Std.std.array.id t w) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, ctor, matchPatternResolutionInstructions,
      matchValues, matchHead, instantiationsAgree, storageRef, x, TypeSystem.Scheme.mono]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := rfl
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup rhs, solcore_eval]

local notation "repImpl_map" => Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».id

solcore_data mappingRepBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p k v =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<mapping($1,$0),word>».rep.definition⟩ [(⟨repImpl_map, 0⟩, v), (⟨repImpl_map, 1⟩, k)]

/-- `Typedef.rep` of a `mapping(k => v)` returns its word at every admitted type. -/
theorem mappingRepAll_law {p : Program} (ext : Sol.Std.program.Extends p) (k v : TypeSystem.Ty)
    (valid : InputsAdmitted (mappingRepBody p k v)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (mappingRepBody p k v) [] [mappingRef k v w]) h (.ok (.word w)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := mappingRepBody p k v
  let x : TypedBinder := { id := ⟨repImpl_map, 0⟩, name := "x", scheme := .mono (mapType k v) }
  let payload : TypedBinder := { id := ⟨repImpl_map, 1⟩, name := "y", scheme := .mono .word }
  let stmt (i : Nat) : StatementId := ⟨⟨repImpl_map, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨repImpl_map, i⟩⟩
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.std.mapping.id, 0⟩,
    [(⟨Sol.Std.std.mapping.id, 0⟩, k), (⟨Sol.Std.std.mapping.id, 1⟩, v)], [.word], x.scheme.body⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.constructor Load.emptySpan none [] "mapping" 1, x.scheme.body, .constructor ctor [.binder payload], []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨repImpl_map, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := x.scheme.body, form := .reference "x" (.local x.id) } := rfl
  have rhs : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := .word, form := .reference "y" (.local payload.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 1 := rfl
  have matched : selectCase? ctx (mappingRef k v w) m.cases m.defaultBody =
      some (.arm [stmt 2] [(payload, .word w)]) := by
    change (selectCase? ctx (mappingRef k v w) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, ctor, matchPatternResolutionInstructions,
      matchValues, matchHead, instantiationsAgree, x, TypeSystem.Scheme.mono]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := rfl
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup rhs, solcore_eval]

/-- `Typedef.abs` of a one-word wrapper: `abs(w)` is the wrapper's value `encode w`. -/
syntax "solcore_word_abs " ident " as " ident (" in " ident)? (" at " term)? " using " term : command

elab_rules : command
  | `(solcore_word_abs $impl:ident as $name:ident $[in $base]? $[at $types]? using $encoder) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let types ← match types with | some ts => pure ts | none => `([])
    let fn := mkIdent (impl.getId ++ `abs.definition)
    let encode := mkIdentFrom name (name.getId ++ `encode)
    let body := mkIdent (name.getId ++ `body)
    let law := mkIdentFrom name (name.getId ++ `law)
    elabCommand (← `(solcore_data $encode : Word → Value := $encoder))
    elabCommand (← `(solcore_prepare $fn as $name in $base at $types))
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (w : Word) (h : Heap) : CallOutcome (invokeBody p ($body p) [] [.word w]) h (.ok ($encode w)) h.evm := by
      solcore_run $name:ident [$encode:term, storageRef, wrapped, mappingRef]))

/-- `Typedef<ABITuple<t>, t>` at a payload type `t`: `abs(v)` is `ABITuple(v)` and `rep` takes it
back, for every value `v`. The laws are `<name>.Abs.law` and `<name>.Rep.law`. -/
syntax "solcore_abi_tuple " "at " term " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple at $ty as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let ty ← typeSyntax ty
    let absName := mkIdentFrom name (name.getId ++ `Abs)
    let repName := mkIdentFrom name (name.getId ++ `Rep)
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».abs.definition as $absName in $base at [$ty]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Typedef<ABITuple($0),$0>».rep.definition as $repName in $base at [$ty]))
    elabCommand (← `(@[solcore_law] theorem $(mkIdentFrom absName (absName.getId ++ `law)) {p : Program}
        (ext : Program.Extends $base p) (v : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(mkIdent (absName.getId ++ `body)) p) [] [v]) h (.ok (abiTuple $ty v)) h.evm := by
      solcore_run $absName:ident [abiTuple]))
    elabCommand (← `(@[solcore_law] theorem $(mkIdentFrom repName (repName.getId ++ `law)) {p : Program}
        (ext : Program.Extends $base p) (v : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(mkIdent (repName.getId ++ `body)) p) [] [abiTuple $ty v]) h (.ok v) h.evm := by
      solcore_run $repName:ident [abiTuple]))

solcore_word_rep Sol.Std.std.«impl#Typedef<byte,word>» as RepByte using (wrapped Sol.Std.std.byte.id)
solcore_word_abs Sol.Std.std.«impl#Typedef<byte,word>» as AbsByte using (wrapped Sol.Std.std.byte.id)
solcore_word_rep Sol.Std.std.«impl#Typedef<CalldataWordReader,word>» as RepReader
  using (wrapped Sol.Std.std.CalldataWordReader.id)
solcore_word_abs Sol.Std.std.«impl#Typedef<CalldataWordReader,word>» as AbsReader
  using (wrapped Sol.Std.std.CalldataWordReader.id)

-- The references at the types std reads and writes them at.
solcore_word_abs Sol.Std.std.«impl#Typedef<memory($0),word>» as AbsMemoryString at [.string]
  using (storageRef Sol.Std.std.memory.id .string)
solcore_word_abs Sol.Std.std.«impl#Typedef<memory($0),word>» as AbsMemoryBytes at [bytesTy]
  using (storageRef Sol.Std.std.memory.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageWord at [.word]
  using (storageRef Sol.Std.std.storage.id .word)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageUint at [Uint]
  using (storageRef Sol.Std.std.storage.id Uint)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageAddress at [Addr]
  using (storageRef Sol.Std.std.storage.id Addr)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageBytes32 at [B32]
  using (storageRef Sol.Std.std.storage.id B32)
solcore_word_abs Sol.Std.std.«impl#Typedef<storage($0),word>» as AbsStorageBool at [boolTy]
  using (storageRef Sol.Std.std.storage.id boolTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<calldata($0),word>» as AbsCalldataBytes at [bytesTy]
  using (storageRef Sol.Std.std.calldata.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<returndata($0),word>» as AbsReturndataBytes at [bytesTy]
  using (storageRef Sol.Std.std.returndata.id bytesTy)
solcore_word_rep Sol.Std.std.«impl#Typedef<returndata($0),word>» as RepReturndataBytes at [bytesTy]
  using (storageRef Sol.Std.std.returndata.id bytesTy)
solcore_word_abs Sol.Std.std.«impl#Typedef<array($0),word>» as AbsArrayUint at [Uint]
  using (storageRef Sol.Std.std.array.id Uint)
solcore_word_rep Sol.Std.std.«impl#Typedef<array($0),word>» as RepArrayUint at [Uint]
  using (storageRef Sol.Std.std.array.id Uint)
-- `impl<member, index> Typedef<mapping(index => member), word>`: the value type comes first.
solcore_word_abs Sol.Std.std.«impl#Typedef<mapping($1,$0),word>» as AbsMappingAddressUint at [Uint, Addr]
  using (mappingRef Addr Uint)
solcore_word_rep Sol.Std.std.«impl#Typedef<mapping($1,$0),word>» as RepMappingAddressUint at [Uint, Addr]
  using (mappingRef Addr Uint)
solcore_abi_tuple at Uint as TupleUint
solcore_abi_tuple at (TypeSystem.Ty.product Uint Uint) as TupleUintUint

solcore_prepare Sol.Std.std.«impl#Typedef<bytes4,word>».abs.definition as Bytes4Abs

/-- `Typedef.abs` at `bytes4` is the checking `bytes4(w)`: a word with a bit above the low 32
reverts with `DirtyPaddingForBytes4()`. -/
@[solcore_law] theorem bytes4Abs_law {p : Program} (ext : Sol.Std.program.Extends p) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes4Abs.body p) [] [.word w]) h
      (guardedResult (decide (Bytes4Clean w)) (bytes4Value w) dirtyBytes4)
      (guardedState (decide (Bytes4Clean w)) dirtyBytes4 h.evm) := by
  by_cases clean : Bytes4Clean w <;> solcore_run Bytes4Abs [guardedResult, guardedState, Bytes4Clean, clean]

end Solcore.Prove.StdLaws
