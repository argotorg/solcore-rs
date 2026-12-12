import StdProofs.Entry
import StdProofs.Entry.Observation
import StdProofs.ABI.Selected
import Lean.LabelAttribute

/-! Lift a prepared method specification through its certified row at the loaded runtime
(moved from solcore-lean's `Project/Entry/Command.lean`; unchanged against the head std). -/

register_label_attr solcore_entry_premise
register_simp_attr solcore_entry_memory

namespace Solcore.Prove.Project.Entry
open Lean Meta Elab Term Command Tactic
open StdLaws StdLaws.Entry SourceSemantics Dynamic Eval

initialize frames : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun m (spec, frame) => m.insert spec frame }

/-- Associate the stronger cell-prefix equation with a method specification. -/
elab "solcore_entry_frame " spec:ident " using " frame:ident : command => do
  let pair ← liftTermElabM do
    return (← realizeGlobalConstNoOverloadWithInfo spec, ← realizeGlobalConstNoOverloadWithInfo frame)
  frames.add pair

private def specialize (n : Name) (p refl : Expr) : MetaM Expr := do
  let fn := Lean.mkConst n
  if let .forallE _ dom _ _ := (← inferType fn) then
    if dom.isConstOf ``Program then return mkApp2 fn p refl
  return fn

/-- `ABI/TupleValueDispatch.lean`'s codec and argument value, named here because that file builds on
`ABIGeneric`, which imports this one through `Memory`; `StdProofs` imports both. -/
private def uintPairCodec : Name := `Solcore.Prove.StdLaws.DispatchUintPairValue
private def uintPairValueName : Name := `Solcore.Prove.StdLaws.uintPairValue

/-- ABI codecs whose wire, callback and RETURN equations have been proved. -/
private def codec (args : List Name) (result : Expr) : MetaM (Name × Name) := do
  let ret ← [(``TypeSystem.Ty.unit, `unit), (``TypeSystem.Ty.bool, `bool), (``UintDecode.type, `uint),
    (``AddressDecode.type, `address)].findSomeM? fun (ty, tag) => do
      if ← isDefEq result (Lean.mkConst ty) then return some tag else return none
  match args, ret with
  | [], some `uint => return ((``Dispatch0Uint.wire).getPrefix, `uint)
  | [], some `address => return ((``Dispatch0Address.wire).getPrefix, `address)
  | [`uint], some `unit => return ((``Dispatch1Unit.wire).getPrefix, `unit)
  | [`address], some `unit => return ((``DispatchAddressUnit.wire).getPrefix, `unit)
  | [`address, `uint], some `bool => return ((``Dispatch2Bool.wire).getPrefix, `bool)
  | [`address, `address, `uint], some `bool => return ((``Dispatch3Bool.wire).getPrefix, `bool)
  | [`uintPairValue], some `uint => return (uintPairCodec, `uint)
  | _, _ => throwError "no checked entry codec for arguments {args} and result {result}. \
      The codecs are: () returning uint256 or address; (uint256) or (address) returning (); \
      (address, uint256) or (address, address, uint256) returning bool; and, through the compiler's \
      adapter, the tuple (uint256, uint256) returning uint256"

/-- An argument's codec and its words on the wire: a word, or `TupleValue((x, y))` of two uint256
words, which a row reaches through the compiler's adapter. -/
private def wordArg (v : Expr) : MetaM (Name × Array (Name × Expr)) := do
  if v.isAppOf ``addressValue then return (`address, #[(`address, v.appArg!)])
  if v.isAppOf ``uintValue then return (`uint, #[(`uint, v.appArg!)])
  if v.isAppOf uintPairValueName then
    let #[x, y] := v.getAppArgs | throwError "expected uintPairValue x y, got {v}"
    return (`uintPairValue, #[(`uint, x), (`uint, y)])
  throwError "expected addressValue, uintValue or uintPairValue in the method arguments, got {v}"

/-- Instantiate the source theorem at the state immediately after the runtime's guard. -/
private def atGuard (method : Expr) (xs : Array Expr) (s entered : Expr) : TermElabM Expr := do
  let premises := mkIdent `solcore_entry_premise
  let mut proof := method
  for x in xs do
    let type ← inferType x
    let guarded := type.replaceFVar s entered
    let arg ← if x == s then pure entered else if ← isDefEq type guarded then pure x else do
      elabTermAndSynthesize (← `(by solve_by_elim using $premises:ident)) (some guarded)
    proof := mkApp proof arg
  return proof

/-- Fix the callback heap and flat arguments before comparing its final state.
In particular a revert's scratch state is independent of the two ABI proxy values. -/
private def frameAt (frame : Expr) (binders values : Array Expr) (initial : Expr) : TermElabM Expr :=
  withLocalDeclD `cells (Load.listType (Lean.mkConst ``Cell)) fun cells => do
    let (xs, _, result) ← forallMetaTelescope (← inferType frame)
    let uniform := result.isAppOf ``Framed
    unless uniform || result.isAppOf ``CallOutcome do throwError "expected a Framed or CallOutcome equation"
    let action := result.getAppArgs[if uniform then 0 else 1]!
    unless action.isAppOf ``applyFunction do throwError "expected a cell-prefix equation on the global function"
    let some pattern ← getListLit? action.getAppArgs[3]! | throwError "expected flat callback arguments"
    unless pattern.size == values.size do throwError "cell-prefix equation has a different callback arity"
    for pat in pattern, arg in values do
      if pat.isApp && pat.appArg!.isMVar then
        unless ← isDefEq pat arg do throwError "cell-prefix equation has a different ABI argument {pat}"
    let premises := mkIdent `solcore_entry_premise
    for x in xs do
      if ← x.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType x)
      if ty.isConstOf ``Heap then x.mvarId!.assign (mkApp2 (Lean.mkConst ``Heap.mk) cells initial)
      else if ty.isConstOf ``Evm.State then x.mvarId!.assign initial
      else if ty == (← inferType cells) then x.mvarId!.assign cells
      else if ← isProp ty then
        -- Try the corresponding method premise before comparing unrelated symbolic storage slots.
        let name := (← x.mvarId!.getDecl).userName
        let named ← binders.findM? fun h => do return (← h.fvarId!.getDecl).userName == name
        let solve ← match named with
          | some h =>
            let known ← exprToSyntax h
            `(by have prior := $known; subst_vars; first | exact prior | solve_by_elim using $premises:ident)
          | none => `(by subst_vars; first | assumption | solve_by_elim using $premises:ident)
        let pf ← elabTermAndSynthesize solve (some ty)
        x.mvarId!.assign pf
      else throwError "could not determine the frame parameter of type {ty} from the ABI arguments"
    let call ← instantiateMVars (mkAppN frame xs)
    if uniform then return call
    return ← mkLambdaFVars #[cells] call

/-- Expose room as an entry premise only when the callback state does not already prove it.
`solve_by_elim` sees only the labelled premises: with the method's own hypotheses it unfolds a
final state built of storage writes until the heartbeat limit. -/
private def proveRoom (type : Expr) : TermElabM (Option Expr) := do
  let memory := mkIdent `solcore_entry_memory
  let premises := mkIdent `solcore_entry_premise
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let checkpoint ← saveState
  try
    let rest ← Elab.Tactic.run goal.mvarId! <| Elab.Tactic.withoutRecover do
      evalTactic (← `(tactic| first
        | exact OutputSpace.of_guard (by simp only [freePtr_sstore, freePtr_hashMemory, entryMemory_freePtr, $memory:ident]) (by decide)
        | with_reducible assumption
        | solve_by_elim only using $premises:ident))
    if rest.isEmpty then return some (← instantiateMVars goal)
  catch e => if e.isInterrupt then throw e
  checkpoint.restore
  return none

private def fieldId (ns : Name) (suffix : Name) := mkCIdent (ns ++ suffix)

/-- Translate just the observable result. The method's post-state remains visible inside the encoder's writes. -/
private def encodedOutput (ret : Name) (v post : Expr) : TermElabM (Expr × Expr) := do
  if ret == `unit then
    return (Load.listExpr (Lean.mkConst ``UInt8) #[], mkApp (Lean.mkConst ``unitEncoded) post)
  let repr := if ret == `bool then ``Value.bool else if ret == `address then ``addressValue else ``uintValue
  unless v.isAppOf repr do throwError "expected {repr} as the method result, got {v}"
  let word := if ret == `bool then mkApp (Lean.mkConst ``flagWord) v.appArg! else v.appArg!
  return (mkApp (Lean.mkConst ``Evm.wordBytes) word, mkApp2 (Lean.mkConst ``wordEncoded) post word)

private def liftMethod (pkg row spec : Ident) : TermElabM (Expr × Expr) := do
  let certName ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom pkg (pkg.getId ++ `certificate))
  let ns := certName.getPrefix
  let arm := ns ++ `Methods ++ row.getId
  unless (← getEnv).contains (arm ++ `selected) do throwErrorAt row "no certified entry row {row} in {pkg}"
  let p := (← inferType (Lean.mkConst certName)).getAppArgs[0]!
  let refl := mkApp (Lean.mkConst ``Program.Extends.refl) p
  let methodName ← realizeGlobalConstNoOverloadWithInfo spec
  let method ← specialize methodName p refl
  let some frameName := (frames.getState (← getEnv)).find? methodName
    | throwErrorAt spec "register its cell-prefix equation with solcore_entry_frame {spec} using <theorem>"
  let frameFn ← specialize frameName p refl
  let word := Lean.mkConst (arm ++ `word)
  let runtime := mkApp (Lean.mkConst (ns ++ `Runtime.body)) p
  let dict ← elabTerm (← `(([] : EvidenceEnvironment))) none
  let empty := Load.listExpr (Lean.mkConst ``Value) #[]
  forallTelescope (← inferType method) fun xs result => do
    let success := result.isAppOf ``Returns
    unless success || result.isAppOf ``Reverts do throwErrorAt spec "expected a method Returns or Reverts theorem"
    let r := result.getAppArgs
    let .const bodyName _ := r[1]!.getAppFn
      | throwErrorAt spec "expected the body of a prepared method"
    let s := r[4]!
    unless s.isFVar do throwErrorAt spec "expected the method's initial state to be a parameter"
    let i := mkApp (Lean.mkConst ``entryMemory) s
    let some vs ← getListLit? r[3]! | throwErrorAt spec "expected a flat method argument list"
    let parts ← vs.mapM fun v => liftM (wordArg v)
    let args := parts.flatMap (·.2)
    let (dispatch, ret) ← codec (parts.toList.map Prod.fst) (Lean.mkConst (arm ++ `result))
    let words := Load.listExpr (Lean.mkConst ``Core.Word) (args.map Prod.snd)
    let cd ← mkAppM ``Evm.Call.calldata #[← mkAppM ``Evm.State.call #[s]]
    let wire ← mkEq cd (mkApp2 (Lean.mkConst ``callBytes) word words)
    let zero ← mkEq (mkApp (Lean.mkConst ``Evm.callvalue) s) (Lean.mkConst ``Core.Word.zero)
    let nonpayable := (← getEnv).contains (arm ++ `rejects_value)
    let mut inputs := #[ (`wire, wire) ]
    if nonpayable then inputs := inputs.push (`zero, zero)
    for (kind,w) in args do
      if kind == `address then inputs := inputs.push ((← mkFreshUserName `clean), mkApp (Lean.mkConst ``cleanAddress) w)
    let entered := fun (e : Expr) => e.replaceFVar s i
    let runtimeArgs : Array Expr := #[p,runtime,dict,empty,s]
    let target ← if success then do
      let (bytes, final) ← encodedOutput ret (entered r[5]!) (entered r[6]!)
      pure (mkAppN (Lean.mkConst ``EntryOutputs) (runtimeArgs ++ #[bytes, final]))
    else
      pure (mkAppN (Lean.mkConst ``EntryRevertsExact) (runtimeArgs.push (entered r[5]!)))
    let endClean := inputs.size
    let mut room := none
    if success then
      let space := mkApp2 (Lean.mkConst ``OutputSpace) (toExpr (if ret == `unit then 32 else 64 : Nat)) (entered r[6]!)
      room ← proveRoom space
      if room.isNone then
        inputs := inputs.push (`outputSpace, space)
        let lemma := match (entered r[6]!).getAppFn.constName? with
          | some f => m!"`freePtr ({.ofConstName f} s ..) = freePtr s` for `{.ofConstName f}`"
          | none => m!"`freePtr (f s ..) = freePtr s` for the definition `f` of the final state"
        logInfoAt spec m!"the result's encoding needs room in memory, and {space} was not shown: \
          the entry theorem takes it as the premise `outputSpace`. To drop it, prove {lemma} \
          and tag it `@[solcore_entry_memory]`"
    withLocalDeclsDND inputs fun hs => do
      let pre ← exprToSyntax (← atGuard method xs s i)
      let state ← exprToSyntax s
      let start ← exprToSyntax i
      let wire ← exprToSyntax hs[0]!
      let checks ← (hs.extract (if nonpayable then 2 else 1) endClean).mapM exprToSyntax
      let wargs ← (args.map Prod.snd).mapM exprToSyntax
      let value ← if nonpayable then pure #[← exprToSyntax hs[1]!] else pure #[]
      let program ← exprToSyntax p
      let cert := mkCIdent certName
      let catalog := fieldId p.constName!.getPrefix `faultCatalog
      let resolve := fieldId bodyName.getPrefix `instance_eq
      let dWire := fieldId dispatch `wire
      let dResolve := fieldId dispatch `instance_eq
      let instName := bodyName.getPrefix ++ `instantiation
      let inst := mkCIdent instName
      let cb ← `(GlobalFunction.mk $inst [])
      let resolved := mkApp2 (Lean.mkConst ``GlobalFunction.mk) (Lean.mkConst instName) dict
      unless ← isDefEq resolved (Lean.mkConst (arm ++ `callback)) do
        throwErrorAt spec "method theorem refers to a different callback than {pkg}[{row}]"
      let selector := fieldId arm `word
      let selected := fieldId arm `selected
      let next := fieldId arm `from_doExec
      let eqn ← frameAt frameFn xs vs i
      let frameTerm ← exprToSyntax eqn
      let emptyCells := Load.listExpr (Lean.mkConst ``Cell) #[]
      let after ← exprToSyntax (← inferType (mkApp eqn emptyCells)).getAppArgs.back!
      let bytes ← exprToSyntax target.getAppArgs[5]!
      let kept := mkIdent (← mkFreshUserName `callbackFrame)
      let frame ← `(by subst_vars; exact $kept)
      let routeId := mkIdent (← mkFreshUserName `wireRoute)
      let composed ← if success then do
        let buffer := mkCIdent (match ret with
          | `unit => ``unitBuffer | `uint => ``uintBuffer | `address => ``addressBuffer | _ => ``boolBuffer)
        let extra ← if ret == `unit then pure #[] else pure #[← `(_)]
        let space ← exprToSyntax (room.getD hs.back!)
        let final ← exprToSyntax target.getAppArgs[6]!
        `(Composes.selectedOutput (bs := $bytes) (final := $final) $routeId ($resolve _ (.refl _)) $pre $frame ($buffer (by solcore_extension) $extra* $space))
      else `(Composes.selectedRevert (t := $after) (bs := $bytes) $routeId ($resolve _ (.refl _)) $pre $kept)
      let close ← if success then `(tacticSeq| apply Outputs.atEntry $catalog (Certificate.frame $cert (.refl _) $catalog) rfl; apply Framed.outputs)
        else `(tacticSeq| apply Certificate.revertsExact $cert (.refl _) $catalog (t := $after))
      let pr ← elabTermEnsuringType (← `(by
        have $kept:ident := $frameTerm
        have composed (a b : Value) :=
          (let $routeId:ident := $dWire (p := $program) (by solcore_extension) $cb a b $start $selector $wargs* $wire $checks*; $composed)
        focus $close:tacticSeq
        apply ($selected (.refl _) $state (staticWire_fits $wire (by simp only [List.length_cons, List.length_nil]; decide))
          ((staticWire_header $wire).trans (by decide +kernel))).2
        apply $next (.refl _) $start $value*
        exact framedDispatch ($dResolve _ (by solcore_extension)) (fun a b => (composed a b).framed) _ _)) target
      synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars (← mkForallFVars (xs ++ hs) target), ← mkLambdaFVars (xs ++ hs) (← instantiateMVars pr))

elab "solcore_entry " cert:ident "[" row:str "]" " using " spec:ident " as " result:ident : command => do
  liftTermElabM <| withoutErrToSorry do
    let (type, proof) ← liftMethod cert (mkIdentFrom row (Name.mkSimple row.getString)) spec
    Load.addFact ((← getCurrNamespace) ++ result.getId) type proof

elab "solcore_dispatch " cert:ident "[" row:str "]" " using " spec:ident : tactic => withMainContext do
  let (type, proof) ← liftMethod cert (mkIdentFrom row (Name.mkSimple row.getString)) spec
  let goal ← getMainGoal
  if ← isDefEq type (← goal.getType) then goal.assign proof; replaceMainGoal []
  else
    let remaining ← try goal.apply proof catch _ =>
      throwError "runtime entry statement does not match {cert}[{row}] using {spec}"
    replaceMainGoal remaining
    -- A premise is first matched up to reducible unfolding: at default transparency two
    -- `AddressClean` premises over different words unfold `Word.shiftRight` until the
    -- recursion limit. The plain `assumption` stays as the fallback.
    evalTactic (← `(tactic| all_goals first | with_reducible assumption | assumption))

end Solcore.Prove.Project.Entry
