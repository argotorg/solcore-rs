import Solcore.Prove.Project.Entry.Prepare
import StdProofs.EntryDispatch
import StdProofs.DispatchSignatures

/-! A dispatch row: its `ExecMethod`, selector and guards (moved from solcore-lean's
`Project/Entry/Methods.lean`). At the head std a selector's arguments are a `MethodFields`
dictionary, so `sigArgs` builds a `solcore_fields_*` package, over the `SigString`,
`ABITypeString` and `MethodElement` packages of `DispatchSignatures` for tuples, sums and arrays. -/

namespace Solcore.Prove.Project.Entry
open Lean Meta Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval StdLaws StdLaws.Entry
open Core (Word)

private def member (pair : Expr) : MetaM (Name × Array Expr) := do
  let_expr TraitEvidence.implementation _ impl children := pair | throwError "expected a designated signature dictionary"
  let_expr ProgramImplId.declaration id := impl | throwError "expected a loaded signature implementation"
  let some n := id.constName? | throwError "signature implementation is not a loaded identity"
  let some cs ← getListLit? children | throwError "expected signature premises"
  return (n.getPrefix, cs)

/-- std's own scalar types: their `SigString` and `MethodFields` packages. -/
private def scalars : List (Name × Name × Name) :=
  [(`Sol.Std.dispatch.«impl#SigString<()>», ``SigUnit.member, ``FieldsUnit.member),
   (`Sol.Std.dispatch.«impl#SigString<address>», ``SigAddress.member, ``FieldsAddress.member),
   (`Sol.Std.dispatch.«impl#SigString<uint256>», ``SigUint.member, ``FieldsUint.member),
   (`Sol.Std.dispatch.«impl#SigString<bool>», ``SigBool.member, ``FieldsBool.member),
   (`Sol.Std.dispatch.«impl#SigString<bytes32>», ``SigBytes32.member, ``FieldsBytes32.member),
   (`Sol.Std.dispatch.«impl#SigString<bytes4>», ``SigBytes4.member, ``FieldsBytes4.member),
   (`Sol.Std.dispatch.«impl#SigString<memory(string)>», ``SigMemString.member, ``FieldsMemString.member),
   (`Sol.Std.dispatch.«impl#SigString<memory(bytes)>», ``SigMemBytes.member, ``FieldsMemBytes.member)]

private def dispatchImpl (s : String) : Name := `Sol.Std.dispatch ++ Name.mkSimple s!"impl#{s}"

/-- The children of a dictionary of `impl`, which has `n` premises. -/
private def children (ev : Expr) (n : Nat) : CommandElabM (Name × Array Expr) := do
  let (impl, cs) ← liftTermElabM (member ev)
  unless cs.size == n do throwError "{impl} needs {n} premise dictionaries, and has {cs.size}"
  return (impl, cs)

mutual
/-- Walk a `SigString` dictionary: std's scalars, a pair, a `TupleValue`, a sum, or an array. -/
private partial def sigOf (base label : Ident) (ev : Expr) : CommandElabM Ident := do
  let (n, cs) ← liftTermElabM (member ev)
  if let some (_, sig, _) := scalars.find? (·.1 == n) then return mkIdent sig.getPrefix
  if n == dispatchImpl "SigString<($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigOf base (field label `Left) a
    let right ← sigOf base (field label `Right) b
    elabCommand (← `(solcore_sig_pair $left $right as $label in $base))
    return label
  if n == dispatchImpl "SigString<TupleValue($0)>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let inner ← sigOf base (field label `Inner) a
    elabCommand (← `(solcore_sig_tuple $inner as $label in $base))
    return label
  if n == dispatchImpl "SigString<sum($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigOf base (field label `Left) a
    let right ← sigOf base (field label `Right) b
    elabCommand (← `(solcore_sig_sum $left $right as $label in $base))
    return label
  if n == dispatchImpl "SigString<calldata(array($0))>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let elem ← typeOf base (field label `Element) a
    elabCommand (← `(solcore_sig_calldata_array $elem as $label in $base))
    return label
  if n == dispatchImpl "SigString<memory(DynArray($0))>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let elem ← typeOf base (field label `Element) a
    elabCommand (← `(solcore_sig_memory_array $elem as $label in $base))
    return label
  throwError "unsupported ABI argument signature implementation {n} ({cs.size} premises)"

/-- Walk an `ABITypeString` dictionary: through a `SigString`, the unit, or a pair. -/
private partial def typeOf (base label : Ident) (ev : Expr) : CommandElabM Ident := do
  let (n, cs) ← liftTermElabM (member ev)
  if n == dispatchImpl "ABITypeString<$0>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let sig ← sigOf base (field label `Sig) a
    elabCommand (← `(solcore_type_leaf $sig as $label in $base))
    return label
  if n == dispatchImpl "ABITypeString<()>" then
    elabCommand (← `(solcore_type_unit as $label in $base))
    return label
  if n == dispatchImpl "ABITypeString<($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigOf base (field label `Left) a
    let right ← sigOf base (field label `Right) b
    elabCommand (← `(solcore_type_pair $left $right as $label in $base))
    return label
  throwError "unsupported ABI type string implementation {n} ({cs.size} premises)"
end

mutual
/-- Walk the arguments' `MethodFields` dictionary: a leaf over a `SigString`, a pair, a
`TupleValue`, a sum, or an array. -/
private partial def sigArgs (base label : Ident) (ev : Expr) : CommandElabM Ident := do
  let (n, cs) ← liftTermElabM (member ev)
  if n == dispatchImpl "MethodFields<$0>" then
    let (_, #[leaf]) ← children ev 1 | unreachable!
    let (sig, _) ← liftTermElabM (member leaf)
    if let some (_, _, fields) := scalars.find? (·.1 == sig) then return mkIdent fields.getPrefix
    let sig ← sigOf base (field label `Sig) leaf
    elabCommand (← `(solcore_fields_leaf $sig as $label in $base))
    return label
  if n == dispatchImpl "MethodFields<($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigArgs base (field label `Left) a
    let right ← sigArgs base (field label `Right) b
    elabCommand (← `(solcore_fields_pair $left $right as $label in $base))
    return label
  if n == dispatchImpl "MethodFields<TupleValue($0)>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let inner ← sigArgs base (field label `Inner) a
    elabCommand (← `(solcore_fields_tuple $inner as $label in $base))
    return label
  if n == dispatchImpl "MethodFields<sum($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigArgs base (field label `Left) a
    let right ← sigArgs base (field label `Right) b
    elabCommand (← `(solcore_fields_sum $left $right as $label in $base))
    return label
  if n == dispatchImpl "MethodFields<calldata(array($0))>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let elem ← elementOf base (field label `Element) a
    elabCommand (← `(solcore_fields_calldata_array $elem as $label in $base))
    return label
  if n == dispatchImpl "MethodFields<memory(DynArray($0))>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let elem ← elementOf base (field label `Element) a
    elabCommand (← `(solcore_fields_memory_array $elem as $label in $base))
    return label
  throwError "unsupported ABI argument fields implementation {n} ({cs.size} premises)"

/-- Walk a `MethodElement` dictionary: through a `MethodFields`, the unit, or a pair. -/
private partial def elementOf (base label : Ident) (ev : Expr) : CommandElabM Ident := do
  let (n, cs) ← liftTermElabM (member ev)
  if n == dispatchImpl "MethodElement<$0>" then
    let (_, #[a]) ← children ev 1 | unreachable!
    let fields ← sigArgs base (field label `Fields) a
    elabCommand (← `(solcore_element_leaf $fields as $label in $base))
    return label
  if n == dispatchImpl "MethodElement<()>" then
    elabCommand (← `(solcore_element_unit as $label in $base))
    return label
  if n == dispatchImpl "MethodElement<($0,$1)>" then
    let (_, #[a, b]) ← children ev 2 | unreachable!
    let left ← sigArgs base (field label `Left) a
    let right ← sigArgs base (field label `Right) b
    elabCommand (← `(solcore_element_pair $left $right as $label in $base))
    return label
  throwError "unsupported ABI method element implementation {n} ({cs.size} premises)"
end

private def selector (base label go : Ident) (m : Load.ContractMethod) : CommandElabM Unit := do
  let matcherPkg := field label `Matches
  prepare matcherPkg base (← direct go `Sol.Std.dispatch.selector_matches)
  let sc ← selected matcherPkg "compute"
  unless sc.owner == `Sol.Std.dispatch.«impl#Selector<Method($0,$1,$2,$3,$4)>».compute do
    throwError "unsupported Selector.compute implementation {sc.owner}"
  let #[_,pay,_,ret,fn] := sc.types | throwError "expected the five parameters of dispatch.Method"
  let #[ne,ae] ← liftTermElabM do
    let some ds ← getListLit? sc.dict | throwError "expected the selector dictionary"
    pure (ds.map (·.appArg!)) | throwError "expected the name and argument signature dictionaries"
  let (impl, _) ← liftTermElabM (member ne)
  let name := field label `Signature
  let args ← sigArgs base (field label `Arguments) ae
  let text := Syntax.mkStrLit m.name
  let signature := Syntax.mkStrLit m.signature
  elabCommand (← `(solcore_sig_leaf $(mkIdent impl) as $name in $base := $text))
  let argsBytes := field args `bytes
  let nameBytes := field name `bytes
  elabCommand (← `(theorem $(field label `signature_eq) :
      $nameBytes ++ [40] ++ $argsBytes ++ [41] = ($signature).toUTF8.data.toList := by decide +kernel))
  let payTy := field label `payability
  let retTy := field label `result
  let fnTy := field label `functionType
  data payTy pay
  data retTy ret
  data fnTy fn
  let payable := mkCIdent (if m.payable then ``Sol.Std.dispatch.Payable.id else ``Sol.Std.dispatch.NonPayable.id)
  elabCommand (← `(theorem $(field label `payability_eq) : $payTy = TypeSystem.Ty.nominal $payable [] := rfl))
  let compute := field label `Selector
  elabCommand (← `(solcore_selector $name $args as $compute in $base at [$payTy, $retTy, $fnTy]))
  let some bytes := ContractRuntime.decodeBytesText? m.selector | throwError "invalid selector {m.selector}"
  unless bytes.size == 4 && ContractRuntime.encodeBytesText bytes == m.selector do throwError "invalid four-byte selector {m.selector}"
  let n := bytes.data.foldl (fun acc byte => acc * 256 + byte.toNat) 0
  let word := field label `word
  let wire := field label `wire
  data wire (toExpr bytes.data.toList)
  elabCommand (← `(abbrev $word := Word.ofNatModulo $(Syntax.mkNumLit (toString n))))
  let hash := field label `selector_eq
  let digest := (Evm.hashBytes m.signature.toUTF8.data.toList).val
  let hashBytes := field label `signature_hash
  elabCommand (← `(theorem $hashBytes : Evm.hashBytes ($signature).toUTF8.data.toList =
      Word.ofNatModulo $(Syntax.mkNumLit (toString digest)) := by decide +kernel))
  elabCommand (← `(theorem $hash : methodSelector $nameBytes $argsBytes = $word := by
    rw [methodSelector, $(field label `signature_eq):term, $hashBytes:term]
    decide +kernel))
  elabCommand (← `(theorem $(field label `wire_eq) : selectorWord $wire = $word := by decide +kernel))
  let matchLaw := field label `matches
  elabCommand (← `(theorem $matchLaw {p : Program} (ext : Program.Extends $base p) (proxy : Value) (h : Heap)
      (full : 4 ≤ h.evm.call.calldata.length) :
      CallOutcome (applyFunction p $(field matcherPkg `instantiation) $(field matcherPkg `evidence) [proxy]) h
        (.ok (.bool (decide (selectorWord h.evm.call.calldata = $word)))) h.evm := by
    have computed := $(field compute `law) ext
    have rep := @$(mkCIdent ``RepBytes4.law) p (by solcore_extension)
    simp only [$(mkCIdent ``RepBytes4.encode):term] at rep
    solcore_run $matcherPkg:ident [calldata_selector _ full, $hash:term]))

/-- Check the guard and forward a terminal result from the actual do_exec call site. -/
private def guards (base label : Ident) (args rets callback : Expr) (payable : Bool) : CommandElabM Unit := do
  let exec := field label `Exec
  let (inst, call) ← directCall exec `Sol.Std.dispatch.do_exec
  let dict := field label `abiDictionary
  let actuals := field label `abiArguments
  data dict call.dict
  data actuals (Load.listExpr (mkConst ``Value) #[args, rets, callback])
  let abi := field label `doExec
  let row := field label `row
  let desc := field label `descriptor
  elabCommand (← `(solcore_data $abi : Program → EvalM Value := fun p => applyFunction p $inst $dict $actuals))
  let zero ← if payable then pure #[] else pure #[← `(bracketedBinder| (zero : Evm.callvalue s = Core.Word.zero))]
  elabCommand (← `(theorem $(field label `from_doExec) {p : Program} (ext : Program.Extends $base p)
      (s : Evm.State) {t : Evm.State} {why : SemanticFault} $zero:bracketedBinder*
      (run : Halts ($abi p) s why t) : Halts (Arm.call $row p) s why t := by
    change ∀ cs, CallOutcome (applyFunction p $inst $dict $actuals) ⟨cs,s⟩ _ t at run
    dsimp only [$dict:term, $actuals:term] at run
    intro cells
    change CallOutcome (invokeBody p ($(field exec `body) p) $(field exec `evidence) [$desc]) _ _ _
    solcore_run $exec:ident [$desc:term]))
  unless payable do
    elabCommand (← `(theorem $(field label `rejects_value) {p : Program} (ext : Program.Extends $base p)
        (s : Evm.State) (paid : Evm.callvalue s ≠ Core.Word.zero) :
        Halts (Arm.call $row p) s (.halted (.revert [0xb5, 0x98, 0x8e, 0xa3]))
          (selectorState nonpayableSelector s) := by
      intro cells
      change CallOutcome (invokeBody p ($(field exec `body) p) $(field exec `evidence) [$desc]) _ _ _
      solcore_run $exec:ident [$desc:term, paid, selectorFault, nonpayableSelector_bytes]))

/-- The constant of the compiler's adapter for a method: the SAIL function
`<contract>.$solcore$dispatch$adapter$<method>`, next to the method's own `<contract>.<method>.id`. -/
def adapterConstant (methodId : Name) (method : String) : Name :=
  methodId.getPrefix.getPrefix ++ Name.mkSimple ("$solcore$dispatch$adapter$" ++ method) ++ `id

/-- Prepare the actual ExecMethod and its closed codec dictionary and certify the loaded signature. -/
def arm (lib : Load.Loaded) (base go label : Ident) (descriptor : Expr) (m : Load.ContractMethod) :
    CommandElabM Ident := do
  let #[_,_,args,rets,callback] ← liftTermElabM (payload descriptor ``Sol.Std.dispatch.Method.id)
    | throwError "expected the five fields of dispatch.Method"
  let_expr Value.global fn := callback | throwError "expected a global callback for {m.name}"
  let some (_, methodId) := lib.ids.find? (·.1 == Load.idPlaceholder m.function)
    | throwError "missing the identity of {m.name}"
  let called := fn.getUsedConstants
  let adapter ← if called.contains methodId then pure none else do
    let adapterId := adapterConstant methodId m.name
    unless called.contains adapterId do
      throwError "the callback of {m.name} is neither {methodId} nor its adapter {adapterId}"
    pure (some adapterId)
  let adapterTerm ← match adapter with
    | none => `(none)
    | some k => `(some $(mkCIdent k))
  let desc := field label `descriptor
  let global := field label `callback
  data desc descriptor
  data global fn
  let selectedExec ← selected go "exec"
  let expected := if m.payable then `Sol.Std.dispatch.«impl#ExecMethod<Method($0,Payable,$1,$2,$3)>».exec
    else `Sol.Std.dispatch.«impl#ExecMethod<Method($0,NonPayable,$1,$2,$3)>».exec
  unless selectedExec.owner == expected do throwError "expected {expected} for {m.name}"
  let exec := field label `Exec
  prepare exec base selectedExec
  selector base label go m
  let row := field label `row
  elabCommand (← `(solcore_data $row : Arm :=
    ⟨⟨$(Syntax.mkStrLit m.name), $(mkCIdent methodId), $(Syntax.mkStrLit m.selector),
      $(Syntax.mkStrLit m.signature), $(mkIdent (if m.payable then `true else `false))⟩,
     $(field label `wire), $(field label `word), $global, $adapterTerm, $desc, $(field exec `body),
     $(field exec `evidence)⟩))
  elabCommand (← `(theorem $(field label `valid) : Arm.Valid $row := by
    refine ⟨by decide +kernel, by decide +kernel, $(field label `wire_eq), ?_, $(← if adapter.isSome
      then `(Or.inr rfl) else `(Or.inl rfl)), ?_⟩
    · change (Evm.hashBytes ($(Syntax.mkStrLit m.signature)).toUTF8.data.toList).shiftRight (Word.ofNatModulo 224) = _
      rw [← $(field label `signature_eq):term]
      exact $(field label `selector_eq)
    · exact ⟨_, _, _, _, _, rfl, rfl⟩))
  let matcherPkg := field label `Matches
  elabCommand (← `(theorem $(field label `matches_bytes) {p : Program} (ext : Program.Extends $base p)
      (proxy : Value) (h : Heap) (full : 4 ≤ h.evm.call.calldata.length) :
      CallOutcome (applyFunction p $(field matcherPkg `instantiation) $(field matcherPkg `evidence) [proxy]) h
        (.ok (.bool (decide (h.evm.call.calldata.take 4 = $(field label `wire))))) h.evm := by
    have ok := $(field label `matches) ext proxy h full
    rw [← $(field label `wire_eq):term] at ok
    simpa only [selectorWord_eq_iff _ _ full $(field label `valid).width] using ok))
  guards base label args rets callback m.payable
  return row

end Solcore.Prove.Project.Entry

