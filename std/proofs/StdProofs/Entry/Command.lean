import StdProofs.Entry.Prepare
import StdProofs.Entry.Observation
import StdProofs.ABI.Selected

/-! `solcore_entry C["m"] using spec as name` lifts a method's `Returns` or `Reverts` theorem
`spec` through the certified row `m` of `solcore_prepare_entry C` to an entry theorem at the loaded
runtime (`EntryOutputs` or `EntryRevertsExact`); `solcore_entry_apply` closes such a goal directly.
The method's cell-prefix equation, registered by `solcore_entry_frame spec using frame`, fixes the
callback's final state. The row's ABI codec is its own, `C.Methods.m.Codec`, which
`solcore_prepare_entry` builds from the row's dictionary (`Entry/Codec`). -/

register_label_attr solcore_entry_premise
register_simp_attr solcore_entry_memory

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Term Command Tactic
open Project.Entry SourceSemantics Dynamic Eval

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

/-- A row's result type as the tag the encoders and buffers are chosen by. -/
private def resultTag (result : Expr) : MetaM Name := do
  let tag ← [(``TypeSystem.Ty.unit, `unit), (``TypeSystem.Ty.bool, `bool), (``UintDecode.type, `uint),
    (``AddressDecode.type, `address)].findSomeM? fun (ty, tag) => do
      if ← isDefEq result (Lean.mkConst ty) then return some tag else return none
  let some tag := tag | throwError "no entry encoder for the result type {result}"
  return tag

/-- The entry codec of the row `arm`, `arm.Codec`: the words the method's argument values `vs` stand
for on the wire, and the premises its `wire` theorem puts on them. -/
private def rowCodec (arm : Name) (vs : Array Expr) : MetaM (Name × Array Expr × Array Expr) := do
  let wire := arm ++ `Codec ++ `wire
  unless (← getEnv).contains wire do
    match (codecGaps.getState (← getEnv)).find? arm with
    | some why => throwError "the row {arm} has no entry codec: `solcore_prepare_entry` builds one from \
        the row's dictionary, and it does not take {why}"
    | none => throwError "the row {arm} has no entry codec"
  let (xs, _, conclusion) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels wire))
  let_expr Composes _ _ _ _ _ flat _ _ := conclusion | throwError "{wire}: expected a `Composes` conclusion"
  let some pattern ← getListLit? flat | throwError "{wire}: expected a list of argument values"
  unless pattern.size == vs.size && (← (pattern.zip vs).allM fun (a, b) => isDefEq a b) do
    throwError "the method's argument values {vs} are not the values {pattern} that the codec of {arm} decodes"
  let mut found : Option (Array Expr) := none
  let mut premises : Array Expr := #[]
  for x in xs do
    let type ← instantiateMVars (← inferType x)
    if found.isSome then
      if ← isProp type then premises := premises.push type
    else if let some (_, _, bytes) := type.eq? then
      if let some (_, ws) := bytes.app2? ``callBytes then found ← getListLit? (← instantiateMVars ws)
  let some words := found | throwError "{wire}: expected a `wire` equation `calldata = callBytes sel ws`"
  return (arm ++ `Codec, words, premises)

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
    let (action, uniform) ← match_expr result with
      | Runs action _ _ _ => pure (action, true)
      | CallOutcome _ action _ _ _ => pure (action, false)
      | _ => throwError "expected a Runs or CallOutcome equation"
    let_expr applyFunction _ _ _ flat := action
      | throwError "expected a cell-prefix equation on the global function"
    let some pattern ← getListLit? flat | throwError "expected flat callback arguments"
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
            -- The `have` only in the branch that uses it: a proof through it alone keeps the
            -- method's premise a premise of the entry theorem.
            `(by first | (have prior := $known; subst_vars; exact prior) | (subst_vars; solve_by_elim using $premises:ident))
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

/-- A value of the encode node's type `ty`, a pair of values for a product, with a metavariable at
each leaf. -/
private partial def nodeValue (ty : Expr) : MetaM Expr := do
  let ty ← whnfD ty
  match_expr ty with
  | Prod a b => mkAppM ``Prod.mk #[← nodeValue a, ← nodeValue b]
  | _ => mkFreshExprMVar ty

/-- A leaf as the method's result states it: the first closed subterm of `v`, or of `v` with its
abbreviations unfolded, that is the leaf up to unfolding. Unification gives the leaf reduced (`⟨7 % wordModulus, _⟩` for `Word.ofNatModulo 7`). -/
private def asStated (v leaf : Expr) : MetaM Expr := do
  let ty ← inferType leaf
  let mut found := none
  let subs ← StateT.run' (s := (#[] : Array Expr)) do
    let rec visit (e : Expr) : StateT (Array Expr) MetaM Unit := do
      unless e.hasLooseBVars || e.hasMVar do modify (·.push e)
      match e with
      | .app f a => visit f; visit a
      | .mdata _ b => visit b
      | _ => pure ()
    visit v
    -- and `v` with its abbreviations unfolded (`sevenHi ptr`'s `Word.ofNatModulo 7`)
    let env ← getEnv
    visit (← deltaExpand v fun n => getReducibilityStatusCore env n == .reducible)
    get
  for c in subs do
    if found.isSome then break
    let ok ← try withNewMCtxDepth do
        pure ((← isDefEq (← inferType c) ty) && (← isDefEq c leaf))
      catch _ => pure false
    if ok then found := some c
  return found.getD leaf

/-- `x`'s pairs with each leaf as `v` states it. -/
private partial def statedValue (v x : Expr) : MetaM Expr := do
  match_expr x with
  | Prod.mk _ _ a b => mkAppM ``Prod.mk #[← statedValue v a, ← statedValue v b]
  | _ => asStated v x

/-- The encode node's value `x` whose source value is the method's result `v`, and the bytes and
final state that RETURN of `abi_encode(v)` gives after `post` (`ABI/EncodeAny`, at `output`). -/
private def nodeOutput (output : Name) (v post : Expr) : TermElabM (Expr × Expr × Expr) := do
  let x ← nodeValue (Lean.mkConst (output ++ `Val))
  unless ← isDefEq (mkApp (Lean.mkConst (output ++ `value)) x) v do
    throwError "the method's result {v} is not a value the row's encoder takes"
  let x ← instantiateMVars x
  if x.hasExprMVar then throwError "the method's result {v} does not fix the encoder's value {x}"
  let stated ← statedValue v x
  let x ← if ← isDefEq (mkApp (Lean.mkConst (output ++ `value)) stated) v then pure stated else pure x
  return (x, mkApp2 (Lean.mkConst (output ++ `bytes)) x post, mkApp2 (Lean.mkConst (output ++ `final)) x post)

/-- A method theorem's conclusion: `Returns p body d vs s v t` or `Reverts p body d vs s data`. -/
private inductive MethodOutcome where
  | returns (value final : Expr)
  | reverts (data : Expr)

private def liftMethod (pkg row spec : Ident) : TermElabM (Expr × Expr) := do
  let certName ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom pkg (pkg.getId ++ `certificate))
  let ns := certName.getPrefix
  let arm := ns ++ `Methods ++ row.getId
  unless (← getEnv).contains (arm ++ `selected) do throwErrorAt row "no certified entry row {row} in {pkg}"
  let_expr Certificate p _ := ← inferType (Lean.mkConst certName) | throwErrorAt pkg "expected an entry certificate"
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
    let (body, flat, s, outcome) ← match_expr result with
      | Returns _ body _ flat s value final => pure (body, flat, s, MethodOutcome.returns value final)
      | Reverts _ body _ flat s data => pure (body, flat, s, MethodOutcome.reverts data)
      | _ => throwErrorAt spec "expected a method Returns or Reverts theorem"
    let success := outcome matches .returns ..
    let .const bodyName _ := body.getAppFn
      | throwErrorAt spec "expected the body of a prepared method"
    unless s.isFVar do throwErrorAt spec "expected the method's initial state to be a parameter"
    let i := mkApp (Lean.mkConst ``entryMemory) s
    let some vs ← getListLit? flat | throwErrorAt spec "expected a flat method argument list"
    let (dispatch, args, checks) ← rowCodec arm vs
    -- A result other than one word or `()` is encoded by an encode node, `arm.Codec.Output`.
    let output := arm ++ `Codec ++ `Output
    let ret ← if (← getEnv).contains (output ++ `buffer) then pure `node
      else resultTag (Lean.mkConst (arm ++ `result))
    let words := Load.listExpr (Lean.mkConst ``Core.Word) args
    let cd ← mkAppM ``Evm.Call.calldata #[← mkAppM ``Evm.State.call #[s]]
    let wire ← mkEq cd (mkApp2 (Lean.mkConst ``callBytes) word words)
    let zero ← mkEq (mkApp (Lean.mkConst ``Evm.callvalue) s) (Lean.mkConst ``Core.Word.zero)
    let nonpayable := (← getEnv).contains (arm ++ `rejects_value)
    let mut inputs := #[ (`wire, wire) ]
    if nonpayable then inputs := inputs.push (`zero, zero)
    for check in checks do inputs := inputs.push ((← mkFreshUserName `clean), check)
    let entered := fun (e : Expr) => e.replaceFVar s i
    let runtimeArgs : Array Expr := #[p,runtime,dict,empty,s]
    -- The observed output bytes and, for a return, the entry's final state.
    let mut node := none
    let (bytes, final) ← match outcome with
      | .returns value post =>
        if ret == `node then do
          let (x, bytes, final) ← nodeOutput output (entered value) (entered post)
          node := some x
          pure (bytes, final)
        else encodedOutput ret (entered value) (entered post)
      | .reverts data => pure (entered data, entered data)
    let target : Expr := match outcome with
      | .returns .. => mkAppN (Lean.mkConst ``EntryOutputs) (runtimeArgs ++ #[bytes, final])
      | .reverts .. => mkAppN (Lean.mkConst ``EntryRevertsExact) (runtimeArgs.push bytes)
    let endClean := inputs.size
    let mut room := none
    if let .returns _ post := outcome then
      let space := match node with
        | some x => mkApp2 (Lean.mkConst (output ++ `Space)) x (entered post)
        | none => mkApp2 (Lean.mkConst ``OutputSpace) (toExpr (if ret == `unit then 32 else 64 : Nat)) (entered post)
      -- An encode node's room depends on the value it encodes: the entry theorem takes it.
      room ← if node.isSome then pure none else proveRoom space
      if room.isNone then
        inputs := inputs.push (`outputSpace, space)
      if room.isNone && node.isNone then
        let lemma := match (entered post).getAppFn.constName? with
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
      let wargs ← args.mapM exprToSyntax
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
      let_expr CallOutcome _ _ _ _ afterState := ← inferType (mkApp eqn emptyCells)
        | throwErrorAt spec "expected the cell-prefix equation's CallOutcome"
      let after ← exprToSyntax afterState
      let bytes ← exprToSyntax bytes
      let kept := mkIdent (← mkFreshUserName `callbackFrame)
      let frame ← `(by subst_vars; exact $kept)
      let routeId := mkIdent (← mkFreshUserName `wireRoute)
      let composed ← if success then do
        let space ← exprToSyntax (room.getD hs.back!)
        let final ← exprToSyntax final
        let buffer ← match node, outcome with
          | some x, .returns _ post =>
            `($(mkCIdent (output ++ `buffer)) (by solcore_extension) $(← exprToSyntax x) $(← exprToSyntax (entered post)) $space)
          | _, _ =>
            let buffer := mkCIdent (match ret with
              | `unit => ``unitBuffer | `uint => ``uintBuffer | `address => ``addressBuffer | _ => ``boolBuffer)
            let extra ← if ret == `unit then pure #[] else pure #[← `(_)]
            `($buffer (by solcore_extension) $extra* $space)
        `(Composes.selectedOutput (bs := $bytes) (final := $final) $routeId ($resolve _ (.refl _)) $pre $frame $buffer)
      else `(Composes.selectedRevert (t := $after) (bs := $bytes) $routeId ($resolve _ (.refl _)) $pre $kept)
      let close ← if success then `(tacticSeq| apply Outputs.atEntry $catalog (Certificate.frame $cert (.refl _) $catalog) rfl; apply Runs.outputs)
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
      -- A method premise `atGuard` proved at the entry state, unused by the proof, is no premise of
      -- the entry theorem: over the transaction's state it may not even hold (`freePtr s = 128`).
      let pr ← instantiateMVars pr
      let kept ← xs.filterM fun x => return !(← isProp (← inferType x)) || pr.containsFVar x.fvarId!
      return (← instantiateMVars (← mkForallFVars (kept ++ hs) target), ← mkLambdaFVars (kept ++ hs) pr)

elab "solcore_entry " cert:ident "[" row:str "]" " using " spec:ident " as " result:ident : command => do
  liftTermElabM <| withoutErrToSorry do
    let (type, proof) ← liftMethod cert (mkIdentFrom row (Name.mkSimple row.getString)) spec
    Load.addFact ((← getCurrNamespace) ++ result.getId) type proof

/-- Close an entry goal by `solcore_entry`'s lift of `spec` through the row, or apply it and leave
the premises it does not discharge. -/
elab "solcore_entry_apply " cert:ident "[" row:str "]" " using " spec:ident : tactic => withMainContext do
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

end Solcore.Prove.StdLaws.Entry
