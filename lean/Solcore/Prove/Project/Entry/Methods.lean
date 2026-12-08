import Solcore.Prove.Project.Entry.Prepare
import Solcore.Prove.Std.Laws.EntryDispatch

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

private def sigArgs (base label : Ident) (ev : Expr) : Nat → CommandElabM Ident
  | 0 => throwError "signature dictionary exceeds its expression size"
  | fuel + 1 => do
    let (n, cs) ← liftTermElabM (member ev)
    if n == `Sol.Std.dispatch.«impl#SigString<()>» then return mkIdent (``SigUnit.member).getPrefix
    if n == `Sol.Std.dispatch.«impl#SigString<address>» then return mkIdent (``SigAddress.member).getPrefix
    if n == `Sol.Std.dispatch.«impl#SigString<uint256>» then return mkIdent (``SigUint.member).getPrefix
    if n == `Sol.Std.dispatch.«impl#SigString<bool>» then return mkIdent (``SigBool.member).getPrefix
    if n == `Sol.Std.dispatch.«impl#SigString<($0,$1)>» then
      let #[a,b] := cs | throwError "pair signature needs two component dictionaries"
      let left ← sigArgs base (field label `Left) a fuel
      let right ← sigArgs base (field label `Right) b fuel
      elabCommand (← `(solcore_sig_pair $left $right as $label in $base))
      return label
    throwError "unsupported ABI argument signature implementation {n}"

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
  let args ← sigArgs base (field label `Arguments) ae ae.approxDepth.toNat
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

/-- Prepare the actual ExecMethod and its closed codec dictionary and certify the loaded signature. -/
def arm (base go label : Ident) (descriptor : Expr) (m : Load.ContractMethod) : CommandElabM Ident := do
  let #[_,_,args,rets,callback] ← liftTermElabM (payload descriptor ``Sol.Std.dispatch.Method.id)
    | throwError "expected the five fields of dispatch.Method"
  let_expr Value.global fn := callback | throwError "expected a global callback for {m.name}"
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
    ⟨⟨$(Syntax.mkStrLit m.name), ($global).instantiation.declaration, $(Syntax.mkStrLit m.selector),
      $(Syntax.mkStrLit m.signature), $(mkIdent (if m.payable then `true else `false))⟩,
     $(field label `wire), $(field label `word), $global, $desc, $(field exec `body), $(field exec `evidence)⟩))
  elabCommand (← `(theorem $(field label `valid) : Arm.Valid $row := by
    refine ⟨by decide +kernel, by decide +kernel, $(field label `wire_eq), ?_, rfl, ?_⟩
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

