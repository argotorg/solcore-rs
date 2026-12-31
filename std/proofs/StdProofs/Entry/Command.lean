import StdProofs.Entry.Prepare
import StdProofs.Entry.Observation
import StdProofs.ABI.Selected
import StdProofs.Messages

/-! `solcore_entry C["m"] using spec as name` lifts a method's `Returns` or `Reverts` theorem
`spec` through the certified row `m` of `solcore_prepare_entry C` to an entry theorem at the loaded
runtime (`EntryOutputs` or `EntryRevertsExact`); `solcore_entry_apply` closes such a goal directly.
The method's cell-prefix equation, registered by `solcore_entry_frame spec using frame`, fixes the
callback's final state. The row's ABI codec is its own, `C.Methods.m.Codec`, which
`solcore_prepare_entry` builds from the row's dictionary (`Entry/Codec`).

For a static result, the theorem states the bytes of each word in order and proves the room
for the length and the words when the method's final state allows it. A dynamic result keeps
the codec's `Output.bytes` and takes `Output.Space` at the result and final state.

On a row of separate one-word arguments or no arguments, `name.reads` lifts the same result
through `Codec.reads`. It takes the length bound `fits`, the selector `header` and zero value on
a non-payable row. A row with arguments also takes `full` for the whole head and the checks on
the argument words. On a row without arguments `header` gives the whole head. The method's
premises and result take their argument values from calldata. Bytes past the head are free.
The method's theorem states each argument as a variable of its own. At another argument
`solcore_entry` gives no `name.reads`.

A row with a bytes-like argument (`Entry/Codec`'s dynamic rows) takes canonical calldata,
`canonicalCall sel a`, and its method runs at the state decoding leaves: each pointer the method
takes is the one decoding gives, and its premise that memory holds the bytes there
(`HoldsBytes`) is the codec's `holds<k>`. The entry theorem takes the bytes, the calldata's size
(`short`) and the room the decoded values and any fixed-size result need from the largest entry
pointer (`room`). -/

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

/-- The one-word results beside `()`, `bool`, `uint256` and `address`, by their type: the buffer
theorem of `ABI/ComposeWords`' encoder, which gives the bytes and the final state at the value. -/
private def wordResults : List (Name × Name) :=
  let std := `Solcore.Prove.StdLaws
  [(std ++ `Bytes4Attribs.type, std ++ `bytes4Buffer), (std ++ `Bytes32Attribs.type, std ++ `bytes32Buffer),
   (std ++ `I256Decode.type, std ++ `int256Buffer)] ++
  ([8, 16, 32, 64, 128].map fun n => (std ++ Name.mkSimple s!"U{n}Decode" ++ `type, std ++ Name.mkSimple s!"u{n}Buffer")) ++
  ([8, 16, 32, 64, 128].map fun n => (std ++ Name.mkSimple s!"I{n}Decode" ++ `type, std ++ Name.mkSimple s!"i{n}Buffer"))

/-- A row's result type as the tag the encoders and buffers are chosen by: `unit`, `bool`, `uint`,
`address`, or the buffer theorem of another one-word result. -/
private def resultTag (result : Expr) : MetaM Name := do
  let tag ← [(``TypeSystem.Ty.unit, `unit), (``TypeSystem.Ty.bool, `bool), (``UintDecode.type, `uint),
    (``AddressDecode.type, `address)].findSomeM? fun (ty, tag) => do
      if ← isDefEq result (Lean.mkConst ty) then return some tag else return none
  if let some tag := tag then return tag
  let env ← getEnv
  let tag ← wordResults.findSomeM? fun (ty, buffer) => do
    if env.contains ty && env.contains buffer && (← isDefEq result (Lean.mkConst ty)) then return some buffer
    return none
  let some tag := tag | throwError "no entry encoder for the result type {result}"
  return tag

/-- The entry codec of the row `arm`, `arm.Codec`: the words the method's argument values `vs` stand
for on the wire, the values of the `wire` theorem's binders before its equation (the words, or what a
word encodes: a `bool`'s `b` for `flagWord b`), and the premises its `wire` theorem puts on them. -/
private def rowCodec (arm : Name) (vs : Array Expr) :
    MetaM (Name × Array Expr × Array Expr × Array Expr) := do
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
  let mut equation := 0
  let mut premises : Array Expr := #[]
  for x in xs, k in [0:xs.size] do
    let type ← instantiateMVars (← inferType x)
    if found.isSome then
      if ← isProp type then premises := premises.push type
    else if let some (_, _, bytes) := type.eq? then
      if let some (_, ws) := bytes.app2? ``callBytes then
        found ← getListLit? (← instantiateMVars ws)
        equation := k
  let some words := found | throwError "{wire}: expected a `wire` equation `calldata = callBytes sel ws`"
  let binders ← (xs.extract (equation - words.size) equation).mapM instantiateMVars
  return (arm ++ `Codec, words, binders, premises)

/-- A dynamic row's codec matched to the method `xs ⊢ … vs s …`: the argument the calldata encodes,
the state `call` the method runs from, the words and bytes the codec takes, each pointer binder of
the method with the pointer decoding gives, and each `HoldsBytes` premise (memory holds a bytes-like
argument) or `ArrayAt` premise (calldata holds a calldata array's tail) with the codec's `holds<k>`
that proves it. -/
private structure DynRow where
  arg : Expr
  call : Expr
  words : Array Expr
  bytes : Array Expr
  ptrs : Array (Expr × Expr)
  holds : Array (Expr × Name)

private def dynamicRow? (arm : Name) (xs vs : Array Expr) (s i : Expr) : MetaM (Option DynRow) := do
  let codec := arm ++ `Codec
  let wire := codec ++ `wire
  unless (← getEnv).contains wire do return none
  let (ys, _, conclusion) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels wire))
  let_expr ComposesAt _ _ _ _ _ flat st call _ := conclusion | return none
  let mut start := ys.size
  for y in ys, k in [0:ys.size] do
    if start == ys.size && (← instantiateMVars (← inferType y)).isConstOf ``Evm.State then start := k
  -- `s sel ws* bs* wire short above room`
  let tail := ys.extract start ys.size
  unless ← isDefEq st i do throwError "{wire}: expected the codec at the state after the runtime's guard"
  let some pattern ← getListLit? flat | throwError "{wire}: expected a list of argument values"
  -- The method's words in its values: a word on the wire, or a pointer decoding gives.
  let word := Lean.mkConst ``Core.Word
  let cands ← xs.filterM fun x => return vs.any (·.containsFVar x.fvarId!) && (← isDefEq (← inferType x) word)
  let ms ← cands.mapM fun _ => mkFreshExprMVar word
  let vs' := vs.map (·.replaceFVars cands ms)
  unless pattern.size == vs'.size && (← (pattern.zip vs').allM fun (a, b) => isDefEq a b) do
    throwError "the method's argument values {vs} are not the values {pattern} that the codec of {arm} decodes"
  let mut ptrs := #[]
  for x in cands, m in ms do
    let v ← instantiateMVars m
    if v.isMVar then v.mvarId!.assign x else ptrs := ptrs.push (x, v)
  let mut holds : Array (Expr × Name) := #[]
  let mut k : Nat := 0
  while (← getEnv).contains (codec ++ Name.mkSimple s!"holds{k}") do
    let name := codec ++ Name.mkSimple s!"holds{k}"
    let goal ← instantiateForall (← inferType (Lean.mkConst name)) tail
    let keys := #[s] ++ ptrs.map (·.1)
    let vals ← (#[call] ++ ptrs.map (·.2)).mapM instantiateMVars
    let mut found := none
    for x in xs do
      if found.isSome || holds.any (·.1 == x) then continue
      let ty ← instantiateMVars (← inferType x)
      unless ty.getAppFn.constName? == goal.getAppFn.constName? do continue
      if ← isDefEq (ty.replaceFVars keys vals) goal then found := some x
    let some h := found
      | throwError "the method takes no premise that its argument {k} lies where decoding leaves it: {goal}"
    holds := holds.push (h, name)
    k := k + 1
  let mut words := #[]
  let mut bytes := #[]
  for y in tail.extract 2 tail.size do
    let ty ← instantiateMVars (← inferType y)
    if ← isProp ty then break
    let v ← instantiateMVars y
    if v.hasExprMVar then throwError "{wire}: the method does not fix the codec's argument {y}"
    if ty.isConstOf ``Evm.Bytes then bytes := bytes.push v else words := words.push v
  let some wireY := tail[2 + words.size + bytes.size]? | throwError "{wire}: expected the `wire` premise"
  let some (_, _, coded) := (← instantiateMVars (← inferType wireY)).eq?
    | throwError "{wire}: expected the `wire` equation"
  let call ← instantiateMVars call
  let pointers ← ptrs.mapM fun (x, v) => return (x, ← instantiateMVars v)
  return some { arg := coded.appArg!, call, words, bytes, ptrs := pointers, holds }

/-- Keep the assignments of a successful search. A comparison that reaches the recursion
limit leaves the premise for the next candidate or for the command to report. -/
private def trySearch (search : TermElabM (Option Expr)) : TermElabM (Option Expr) :=
  commitWhenSome? <| tryCatchRuntimeEx search fun e => do
    if e.isInterrupt || (e.isRuntime && !e.isMaxRecDepth) then throw e
    return none

private def proveBy? (type : Expr) (tac : TSyntax `tactic) : TermElabM (Option Expr) := trySearch do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Elab.Tactic.run goal.mvarId! <| Elab.Tactic.withoutRecover (evalTactic tac)
  unless rest.isEmpty do return none
  return some (← instantiateMVars goal)

/-- Prove a method premise at the decoded state from the entry premises, or give none.
`FreeMemory` at the entry state comes from the guard's bound, tried at reducible transparency so
that a premise on another state fails at once. -/
private def provePremise (type : Expr) : TermElabM (Option Expr) := do
  let premises := mkIdent `solcore_entry_premise
  proveBy? type (← `(tactic| first
    | with_reducible exact entry_free _ (by decide)
    | solve_by_elim using $premises:ident
    | (simp only [entryMemory_freePtr]
       first
       | exact entryPtr_above _
       | exact entryPtr_room _ (n := 32) (by decide))))

/-- `freePtr post = freePtr call` by the free pointer's laws, as `entry_space` takes it. -/
private def sameFreePtr (post call : Expr) : TermElabM Bool := withoutModifyingState do
  let memory := mkIdent `solcore_entry_memory
  let type ← mkEq (mkApp (Lean.mkConst `Solcore.Prove.StdLaws.freePtr) post)
    (mkApp (Lean.mkConst `Solcore.Prove.StdLaws.freePtr) call)
  let proof ← proveBy? type (← `(tactic| first
    | simp only [freePtr_sstore, freePtr_hashMemory, freePtr_grow, $memory:ident]
    | rfl))
  return proof.isSome

private def missingPremise {α : Type} (type : Expr) : TermElabM α :=
  throwError "could not prove a method premise at entry. Write a lemma tagged \
    `@[solcore_entry_premise]` that proves{indentExpr type}"

/-- Instantiate the source theorem at the state immediately after the runtime's guard. -/
private def atGuard (method : Expr) (xs : Array Expr) (s entered : Expr) : TermElabM Expr := do
  let mut proof := method
  for x in xs do
    let type ← inferType x
    let guarded := type.replaceFVar s entered
    let arg ← if x == s then pure entered else if ← isDefEq type guarded then pure x else do
      let some pf ← provePremise guarded | missingPremise guarded
      pure pf
    proof := mkApp proof arg
  return proof

/-- `⟨cells, evm⟩.cells` and `⟨cells, evm⟩.evm` reduced. -/
private def reduceHeapFields (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let field := if e.isAppOfArity ``Heap.evm 1 then some 1 else if e.isAppOfArity ``Heap.cells 1 then some 0 else none
    if let some k := field then
      if e.appArg!.isAppOfArity ``Heap.mk 2 then return .done e.appArg!.getAppArgs[k]!
    return .continue)

/-- Fix the callback heap and flat arguments before comparing its final state.
In particular a revert's scratch state is independent of the two ABI proxy values. -/
private def frameAt (frame : Expr) (binders values : Array Expr) (initial : Expr)
    (known : Array Expr := binders) : TermElabM Expr :=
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
      if pat.isApp && pat.appArg!.isMVar || known != binders && pat.hasExprMVar then
        unless ← isDefEq pat arg do throwError "cell-prefix equation has a different ABI argument {pat}"
    let premises := mkIdent `solcore_entry_premise
    if known != binders then
      -- A dynamic row: the state first, then each premise by the method's proof of the same
      -- name (`HoldsBytes` fixes the bytes).
      for x in xs do
        let ty ← instantiateMVars (← inferType x)
        if ty.isConstOf ``Heap then x.mvarId!.assign (mkApp2 (Lean.mkConst ``Heap.mk) cells initial)
        else if ty.isConstOf ``Evm.State then x.mvarId!.assign initial
        else if ty == (← inferType cells) then x.mvarId!.assign cells
      for x in xs do
        if ← x.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← inferType x)
        unless ← isProp ty do continue
        let name := (← x.mvarId!.getDecl).userName
        for h in binders, k in known do
          if ← x.mvarId!.isAssigned then break
          if (← h.fvarId!.getDecl).userName != name then continue
          let proof ← trySearch do
            if ← isDefEq ty (← inferType k) then return some k
            return none
          if let some pf := proof then x.mvarId!.assign pf
    for x in xs do
      if ← x.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType x)
      if ty.isConstOf ``Heap then x.mvarId!.assign (mkApp2 (Lean.mkConst ``Heap.mk) cells initial)
      else if ty.isConstOf ``Evm.State then x.mvarId!.assign initial
      else if ty == (← inferType cells) then x.mvarId!.assign cells
      else if ← isProp ty then
        -- Try the corresponding method premise before comparing unrelated symbolic storage slots.
        let name := (← x.mvarId!.getDecl).userName
        let named ← (binders.zip known).findM? fun (h, _) => do return (← h.fvarId!.getDecl).userName == name
        let prior ← match named with
          | some (_, h) =>
            let known ← exprToSyntax h
            -- The `have` only in the branch that uses it: a proof through it alone keeps the
            -- method's premise a premise of the entry theorem.
            `(tactic| (have prior := $known; subst_vars; exact prior))
          | none => `(tactic| (subst_vars; assumption))
        -- `FreeMemory` at the entry state comes from the guard's bound, as in `provePremise`.
        let candidates := #[prior,
          ← `(tactic| (subst_vars; with_reducible exact entry_free _ (by decide))),
          ← `(tactic| (subst_vars; solve_by_elim using $premises:ident))]
        let some pf ← candidates.findSomeM? (proveBy? ty) | missingPremise ty
        x.mvarId!.assign pf
      else throwError "could not determine the frame parameter of type {ty} from the ABI arguments"
    let call ← instantiateMVars (mkAppN frame xs)
    let framed ← if uniform then pure call else mkLambdaFVars #[cells] call
    if known == binders then return framed
    -- A dynamic row's state is the decoded one: unifying `⟨cells, c⟩.evm` with `c` would unfold `c`.
    mkExpectedTypeHint framed (← reduceHeapFields (← instantiateMVars (← inferType framed)))

/-- Infer the base before looking for `entryMemory initial` so the default `Allocated` instance
never asks us to unify the whole post-state with it. Try the method's own instance before
opening just the head definition of its final state. -/
private def entryAllocation? (initial post : Expr) : MetaM (Option Expr) := do
  let find (state : Expr) : MetaM (Option Expr) := do
    let base ← mkFreshExprMVar (Lean.mkConst ``Evm.State)
    let used ← mkFreshExprMVar (Lean.mkConst ``Nat)
    let .some inst ← trySynthInstance (mkApp3 (Lean.mkConst ``Allocated) state base used) | return none
    let some s := (← instantiateMVars base).consumeMData.app1? ``entryMemory | return none
    unless s == initial do return none
    return some inst
  let post := post.consumeMData
  if let some inst ← find post then return some inst
  unless post.isApp do return none
  let some body ← Meta.delta? post | return none
  find body

/-- Expose room as an entry premise only when the callback state does not already prove it.
`solve_by_elim` sees only the labelled premises: with the method's own hypotheses it unfolds a
final state built of storage writes until the heartbeat limit. Behind a method's messages the
room comes from the guard's bound and the final state's `Allocated` instance. -/
private def proveRoom (type initial : Expr) : TermElabM (Option Expr) := do
  let memory := mkIdent `solcore_entry_memory
  let premises := mkIdent `solcore_entry_premise
  let start ← exprToSyntax initial
  let proof ← proveBy? type (← `(tactic| first
    | exact OutputSpace.of_guard_room (initial := $start)
        (by simp only [freePtr_sstore, freePtr_hashMemory, entryMemory_freePtr, $memory:ident]) (by decide)
    | with_reducible assumption
    | solve_by_elim only using $premises:ident))
  if proof.isSome then return proof
  trySearch do
    let_expr OutputSpace size post := type | return none
    let some inst ← entryAllocation? initial post | return none
    let width ← exprToSyntax size
    let alloc ← exprToSyntax inst
    let proof ← withoutErrToSorry <| elabTermAndSynthesize
      (← `(OutputSpace.of_entry_allocated (s := $start) (size := $width) (at_ := $alloc) (by decide))) none
    return some (← mkExpectedTypeHint proof type)

private def fieldId (ns : Name) (suffix : Name) := mkCIdent (ns ++ suffix)

/-- Translate just the observable result. The method's post-state remains visible inside the encoder's writes. -/
private def encodedOutput (ret : Name) (v post : Expr) : TermElabM (Expr × Expr) := do
  if ret == `unit then
    return (Load.listExpr (Lean.mkConst ``UInt8) #[], mkApp (Lean.mkConst ``unitEncoded) post)
  unless [`bool, `address, `uint].contains ret do
    -- Another one-word result: the bytes and final state its buffer theorem gives at the value.
    let (_, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels ret))
    let_expr BufferOutput _ val st bytes final := ty | throwError "{ret}: expected a `BufferOutput` conclusion"
    unless ← isDefEq val v do throwError "expected {val} as the method result, got {v}"
    unless ← isDefEq st post do throwError "{ret}: expected the encoder to run from the method's final state"
    return (← instantiateMVars bytes, ← instantiateMVars final)
  let repr := if ret == `bool then ``Value.bool else if ret == `address then ``addressValue else ``uintValue
  unless v.isAppOf repr do throwError "expected {repr} as the method result, got {v}"
  let word := if ret == `bool then mkApp (Lean.mkConst ``flagWord) v.appArg! else v.appArg!
  return (mkApp (Lean.mkConst ``Evm.wordBytes) word, mkApp2 (Lean.mkConst ``wordEncoded) post word)

/-- A value of the encode node's type `ty`, a pair of values for a product, with a metavariable at
each leaf other than `()`. -/
private partial def nodeValue (ty : Expr) : MetaM Expr := do
  let ty ← whnfD ty
  if ← isDefEq ty (Lean.mkConst ``Unit) then return Lean.mkConst ``Unit.unit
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

/-- Put `x` for the encoder's argument in a stored word. Reduce the wire function and the
pair projections around it, leaving the method's own terms in `x` as stated. -/
private def storedWord (arg x w : Expr) : MetaM Expr := do
  let w := w.consumeMData.headBeta
  let w := if w.isAppOfArity ``id 2 then w.appArg! else w
  Meta.transform w (skipConstInApp := true) (post := fun e => do
    if e == arg then return .done x
    if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      let_expr Prod.mk _ _ a b := e.appArg!.consumeMData | return .done e
      return .done (if e.isAppOf ``Prod.fst then a else b)
    return .done e)

/-- The encode node's value `x` whose source value is the method's result `v`, the bytes and
final state that RETURN gives after `post`, and the allocation size when it is fixed. -/
private def nodeOutput (output : Name) (v post : Expr) : TermElabM (Expr × Expr × Expr × Option Nat) := do
  let x ← nodeValue (Lean.mkConst (output ++ `Val))
  unless ← isDefEq (mkApp (Lean.mkConst (output ++ `value)) x) v do
    throwError "the method's result {v} is not a value the row's encoder takes"
  let x ← instantiateMVars x
  if x.hasExprMVar then throwError "the method's result {v} does not fix the encoder's value {x}"
  let stated ← statedValue v x
  let x ← if ← isDefEq (mkApp (Lean.mkConst (output ++ `value)) stated) v then pure stated else pure x
  let final := mkApp2 (Lean.mkConst (output ++ `final)) x post
  unless (← getEnv).contains (output ++ `words) do
    return (x, mkApp2 (Lean.mkConst (output ++ `bytes)) x post, final, none)
  let parts ← withLocalDeclD `arg (Lean.mkConst (output ++ `Val)) fun arg => do
    let ws ← Solcore.Prove.Tactic.Helpers.spine (mkApp (Lean.mkConst (output ++ `words)) arg)
    ws.mapM fun w => return mkApp (Lean.mkConst ``Evm.wordBytes) (← storedWord arg x w)
  let mut bytes := Load.listExpr (Lean.mkConst ``UInt8) #[]
  if let some first := parts[0]? then
    bytes := first
    for part in parts.extract 1 parts.size do
      bytes ← mkAppM ``HAppend.hAppend #[bytes, part]
  return (x, bytes, final, some (32 + 32 * parts.size))

/-- A method theorem's conclusion: `Returns p body d vs s v t` or `Reverts p body d vs s data`. -/
private inductive MethodOutcome where
  | returns (value final : Expr)
  | reverts (data : Expr)

private theorem fullAtEntry {s : Evm.State} {n : Nat} (fits : s.call.calldata.length < Core.wordModulus)
    (full : n ≤ s.call.calldata.length) : n ≤ (Evm.calldatasize (entryMemory s)).val := by
  change n ≤ s.call.calldata.length % Core.wordModulus
  rwa [Nat.mod_eq_of_lt fits]

private theorem fullOfHeader {s : Evm.State} {row : Arm} (valid : row.Valid)
    (header : s.call.calldata.take 4 = row.wire) : 4 ≤ s.call.calldata.length := by
  have bound := List.length_take_le' 4 s.call.calldata
  rwa [header, valid.width] at bound

/-- The lift at the values of `Codec.reads`. Its binders after the two proxies, the state and
the length bound are the word checks. Abstracting the method's remaining binders before replacing
its arguments puts the read values in the premises as well as the conclusion. -/
private def readEntry (arm : Name) (reads s route target proof : Expr) (guards values params : Array Expr) :
    TermElabM (Expr × Expr) := do
  forallTelescope (← inferType reads) fun ys result => do
    let_expr Composes _ _ _ _ _ flat st _ := result | throwError "expected a row composition"
    let some vs ← getListLit? flat | throwError "expected the row's argument values"
    let checks := ys.extract 4 ys.size
    let values := values.map (·.consumeMData)
    let mut inputs ← guards.mapM fun h => do
      return ((← h.fvarId!.getDecl).userName, (← inferType h).replaceFVar s st)
    unless vs.isEmpty do
      let cd ← mkAppM ``Evm.Call.calldata #[← mkAppM ``Evm.State.call #[st]]
      let len ← mkAppM ``List.length #[cd]
      inputs := inputs.push (`full, ← mkAppM ``LE.le #[mkNatLit (4 + 32 * vs.size), len])
    withLocalDeclsDND inputs fun hs => do
      let full ← if vs.isEmpty then mkAppM ``fullOfHeader #[Lean.mkConst (arm ++ `valid), hs[1]!]
        else pure hs.back!
      let bound ← mkAppM ``fullAtEntry #[hs[0]!, full]
      let proxies := ys.extract 0 2
      let start := mkApp (Lean.mkConst ``entryMemory) st
      let composed ← mkLambdaFVars proxies (mkAppN reads (proxies ++ #[start, bound] ++ checks))
      let binders := #[st] ++ hs ++ checks
      let keys := #[s, route] ++ guards ++ values
      -- Each one-word value applies its constructor to the decoded word or flag.
      let args := #[st, composed] ++ hs.extract 0 guards.size ++ vs.map (·.appArg!')
      let rest := params.filter fun x => x != s && !values.contains x
      let type := (← mkForallFVars rest target).replaceFVars keys args
      let pr := (← mkLambdaFVars rest proof).replaceFVars keys args
      return (← mkForallFVars binders type, ← mkLambdaFVars binders pr)

private structure Lifted where
  type : Expr
  proof : Expr
  reads : Option (Expr × Expr) := none
  deriving Inhabited

private def liftMethod (pkg row spec : Ident) (withReads := false) : TermElabM Lifted := do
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
    let dyn ← dynamicRow? arm xs vs s i
    let (dispatch, args, values, checks) ← if dyn.isSome then pure (arm ++ `Codec, #[], #[], #[])
      else rowCodec arm vs
    -- A result other than one word or `()` is encoded by an encode node, `arm.Codec.Output`.
    let output := arm ++ `Codec ++ `Output
    let ret ← if (← getEnv).contains (output ++ `buffer) then pure `node
      else resultTag (Lean.mkConst (arm ++ `result))
    let words := Load.listExpr (Lean.mkConst ``Core.Word) args
    let cd ← mkAppM ``Evm.Call.calldata #[← mkAppM ``Evm.State.call #[s]]
    let wire ← match dyn with
      | some d => mkEq cd (mkApp2 (Lean.mkConst `Solcore.Prove.StdLaws.canonicalCall) word d.arg)
      | none => mkEq cd (mkApp2 (Lean.mkConst ``callBytes) word words)
    let zero ← mkEq (mkApp (Lean.mkConst ``Evm.callvalue) s) (Lean.mkConst ``Core.Word.zero)
    let nonpayable := (← getEnv).contains (arm ++ `rejects_value)
    let mut inputs := #[ (`wire, wire) ]
    if nonpayable then inputs := inputs.push (`zero, zero)
    for check in checks do inputs := inputs.push ((← mkFreshUserName `clean), check)
    let endChecks := inputs.size
    -- A dynamic row: the method's state and pointers as decoding leaves them, and each method
    -- premise those change proved there or taken by the entry theorem.
    let enterK := #[s] ++ (dyn.map (·.ptrs.map (·.1))).getD #[]
    let enterV := (dyn.map fun d => #[d.call] ++ d.ptrs.map (·.2)).getD #[i]
    let entered := fun (e : Expr) => e.replaceFVars enterK enterV
    -- A fixed output size includes the length word. A dynamic result takes its node's Space.
    let mut size : Option Nat := if ret == `node then none else some (if ret == `unit then 32 else 64)
    let mut node := none
    let (bytes, final) ← match outcome with
      | .returns value post =>
        if ret == `node then do
          let (x, bytes, final, width) ← nodeOutput output (entered value) (entered post)
          node := some x
          size := width
          pure (bytes, final)
        else encodedOutput ret (entered value) (entered post)
      | .reverts data => pure (entered data, entered data)
    let mut proved : Array (Expr × Expr) := #[]
    let mut extra : Array Expr := #[]
    if let some d := dyn then
      let modulus := Lean.mkConst ``Core.wordModulus
      inputs := inputs.push (`short, ← mkAppM ``LT.lt #[← mkAppM ``List.length #[cd], modulus])
      -- Allow room for decoding and any fixed result even at the largest entry pointer.
      let used ← mkAppM ``HAdd.hAdd #[Lean.mkConst ``entryPtrMax, mkApp (Lean.mkConst `Solcore.Prove.StdLaws.Arg.alloc) d.arg]
      inputs := inputs.push (`room, ← match size with
        | none => mkAppM ``LT.lt #[used, modulus]
        | some n => mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[used, mkNatLit n], modulus])
      for x in xs do
        let ty ← inferType x
        unless (← isProp ty) && !d.holds.any (·.1 == x) do continue
        let entered := ty.replaceFVars enterK enterV
        if entered == ty then continue
        match ← provePremise entered with
        | some pf => proved := proved.push (x, pf)
        | none =>
          inputs := inputs.push ((← x.fvarId!.getDecl).userName, entered)
          extra := extra.push x
    let runtimeArgs : Array Expr := #[p,runtime,dict,empty,s]
    let target : Expr := match outcome with
      | .returns .. => mkAppN (Lean.mkConst ``EntryOutputs) (runtimeArgs ++ #[bytes, final])
      | .reverts .. => mkAppN (Lean.mkConst ``EntryRevertsExact) (runtimeArgs.push bytes)
    let endClean := endChecks
    -- A dynamic row's static result: its output space follows from `room` when the method leaves the
    -- free pointer where decoding put it (not when it decodes into memory itself).
    let mut dynSpace := dyn.isSome && size.isSome
    if let (some d, .returns _ post) := (dyn, outcome) then
      if dynSpace then dynSpace ← sameFreePtr (entered post) d.call
    let mut room := none
    if let .returns _ post := outcome then
      let space := match size with
        | some n => mkApp2 (Lean.mkConst ``OutputSpace) (toExpr n) (entered post)
        | none => mkApp2 (Lean.mkConst (output ++ `Space)) node.get! (entered post)
      room ← if size.isNone || dynSpace then pure none else proveRoom space s
      if room.isNone && !dynSpace then
        inputs := inputs.push (`outputSpace, space)
      if room.isNone && size.isSome && !dynSpace then
        let state := match (entered post).getAppFn.constName? with
          | some f => m!"({.ofConstName f} s ..)"
          | none => m!"(f s ..)"
        logInfoAt spec m!"the result's encoding needs room in memory, and this was not shown:\
          {indentExpr space}\n\
          The entry theorem takes it as the premise `outputSpace`. If the method leaves the free pointer \
          unchanged, prove `freePtr {state} = freePtr s` and tag the lemma `@[solcore_entry_memory]`. \
          If the method writes messages, give an instance `Allocated {state} s c`, where `c` is the \
          number of bytes they take."
    withLocalDeclsDND inputs fun hs => do
      -- A dynamic row's method premises: `holds<k>`, proved, or the entry's own.
      let mut known := xs
      let mut dynArgs : Array Term := #[]
      let mut dynSpaceProof : Option Expr := none
      if let some d := dyn then
        let short := hs[endChecks]!
        let roomH ← exprToSyntax hs[endChecks + 1]!
        let lemma := fun (n : Name) => mkCIdent (`Solcore.Prove.StdLaws ++ n)
        let sS ← exprToSyntax s
        let above ← elabTermEnsuringType (← `($(lemma `entry_above) $sS)) none
        let roomP ← elabTermEnsuringType (← if size.isNone then `($(lemma `entry_room_lt) $sS $roomH)
          else `($(lemma `entry_room) $sS (by decide) $roomH)) none
        let codecArgs := #[i, word] ++ d.words ++ d.bytes ++ #[hs[0]!, short, above, roomP]
        known ← xs.mapM fun x => do
          if let some (_, name) := d.holds.find? (·.1 == x) then return mkAppN (Lean.mkConst name) codecArgs
          if let some (_, pf) := proved.find? (·.1 == x) then return pf
          if let some j := extra.findIdx? (· == x) then return hs[endChecks + 2 + j]!
          if let some j := enterK.findIdx? (· == x) then return enterV[j]!
          return x
        dynArgs ← (d.words ++ d.bytes ++ #[hs[0]!, short, above, roomP]).mapM exprToSyntax
        if dynSpace then
          if let .returns _ post := outcome then
            let memory := mkIdent `solcore_entry_memory
            let free := mkCIdent (dispatch ++ `freePtr)
            let fpArgs ← codecArgs.mapM exprToSyntax
            let postS ← exprToSyntax (entered post)
            let callS ← exprToSyntax d.call
            let size := toExpr size.get!
            dynSpaceProof := some (← elabTermEnsuringType (← `($(lemma `entry_space) ($free $fpArgs*)
              (by first | simp only [freePtr_sstore, freePtr_hashMemory, freePtr_grow, $memory:ident] | rfl
                  : freePtr $postS = freePtr $callS) $roomH)) (mkApp2 (Lean.mkConst ``OutputSpace) size (entered post)))
      -- `subst_vars` in a frame proof reverts every hypothesis that mentions the argument.
      -- The common lift keeps the wire equation and its checks out of that context.
      -- `name.reads` puts the read values for the method's arguments: each is a parameter of
      -- its own. A method theorem at another argument gives no `name.reads`.
      let variables := values.map (·.consumeMData)
      let distinct := variables.all (·.isFVar) && (variables.toList.eraseDups).length == variables.size
      let readRow := withReads && distinct && (← getEnv).contains (dispatch ++ `reads)
      let wireChecks := hs.extract (if nonpayable then 2 else 1) endClean
      let wireOnly := if readRow then (#[hs[0]!] ++ wireChecks).map (·.fvarId!) else #[]
      let pre ← exprToSyntax (← if dyn.isSome then pure (mkAppN method known)
        else withErasedFVars wireOnly (atGuard method xs s i))
      let state ← exprToSyntax s
      let start ← exprToSyntax i
      let wire ← exprToSyntax hs[0]!
      let checks ← wireChecks.mapM exprToSyntax
      let wargs ← values.mapM exprToSyntax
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
      let eqn ← if let some d := dyn then frameAt frameFn xs (vs.map entered) d.call known
        else withErasedFVars wireOnly (frameAt frameFn xs vs i)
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
        let space ← exprToSyntax ((dynSpaceProof <|> room).getD hs.back!)
        let final ← exprToSyntax final
        let buffer ← match node, outcome with
          | some x, .returns _ post =>
            let buffer := fieldId output (if size.isSome then `buffer_words else `buffer)
            `($buffer (by solcore_extension) $(← exprToSyntax x) $(← exprToSyntax (entered post)) $space)
          | _, _ =>
            let buffer := mkCIdent (match ret with
              | `unit => ``unitBuffer | `uint => ``uintBuffer | `address => ``addressBuffer | `bool => ``boolBuffer
              | other => other)
            let extra ← if ret == `unit then pure #[] else pure #[← `(_)]
            `($buffer (by solcore_extension) $extra* $space)
        if dyn.isSome then
          `(ComposesAt.selectedOutput (bs := $bytes) (final := $final) $routeId ($resolve _ (.refl _)) $pre $frame $buffer)
        else `(Composes.selectedOutput (bs := $bytes) (final := $final) $routeId ($resolve _ (.refl _)) $pre $frame $buffer)
      else if dyn.isSome then
        `(ComposesAt.selectedRevert (t := $after) (bs := $bytes) $routeId ($resolve _ (.refl _)) $pre $kept)
      else `(Composes.selectedRevert (t := $after) (bs := $bytes) $routeId ($resolve _ (.refl _)) $pre $kept)
      let close ← if success then `(tacticSeq| apply Outputs.atEntry $catalog (Certificate.frame $cert (.refl _) $catalog) rfl; apply Runs.outputs)
        else `(tacticSeq| apply Certificate.revertsExact $cert (.refl _) $catalog (t := $after))
      -- A premise proved at the guard need not hold in the transaction's initial memory.
      -- A dynamic row also replaces the pointers and premises supplied by decoding.
      let replaced := (dyn.map fun d => d.ptrs.map (·.1) ++ d.holds.map (·.1)).getD #[] ++ proved.map (·.1) ++ extra
      let parameters (pr : Expr) : TermElabM (Array Expr) := xs.filterM fun x => return !replaced.contains x &&
        (!(← isProp (← inferType x)) || pr.containsFVar x.fvarId!)
      let finish (pr : Expr) : TermElabM Lifted := do
        synthesizeSyntheticMVarsNoPostponing
        let pr ← instantiateMVars pr
        let params := (← parameters pr) ++ hs
        return { type := ← instantiateMVars (← mkForallFVars params target), proof := ← mkLambdaFVars params pr }
      if dyn.isSome then
        return ← finish (← elabTermEnsuringType (← `(by
          have $kept:ident := $frameTerm
          have composed (a b : Value) :=
            (let $routeId:ident := $dWire (p := $program) (by solcore_extension) $cb a b $start $selector $dynArgs*; $composed)
          focus $close:tacticSeq
          apply ($selected (.refl _) $state $(dynArgs[dynArgs.size - 3]!)
            (($(mkCIdent `Solcore.Prove.StdLaws.canonicalWire_header) $wire).trans (by decide +kernel))).2
          apply $next (.refl _) $start $value*
          exact framedDispatch ($dResolve _ (by solcore_extension)) (fun a b => (composed a b).framed) _ _)) target)
      -- The static lift uses only the two selection premises and the composition at both proxies.
      let via (fits header route : Term) : TermElabM Expr := do
        elabTermEnsuringType (← `(by
          have $kept:ident := $frameTerm
          have composed (a b : Value) := (let $routeId:ident := $route a b; $composed)
          focus $close:tacticSeq
          apply ($selected (.refl _) $state $fits $header).2
          apply $next (.refl _) $start $value*
          exact framedDispatch ($dResolve _ (by solcore_extension)) (fun a b => (composed a b).framed) _ _)) target
      let fits ← if args.size ≤ 3 then `(staticWire_fits $wire (by simp only [List.length_cons, List.length_nil]; decide))
        else `(by rw [$wire:term, callBytes_length]; simp only [List.length_cons, List.length_nil]; decide)
      let header ← `((staticWire_header $wire).trans (by decide +kernel))
      let route ← `(fun (a b : Value) =>
        $dWire (p := $program) (by solcore_extension) $cb a b $start $selector $wargs* $wire $checks*)
      unless readRow do
        return ← finish (← via fits header route)
      let len ← mkAppM ``List.length #[cd]
      let fitTy ← mkAppM ``LT.lt #[len, Lean.mkConst ``Core.wordModulus]
      let headerTy ← mkEq (← mkAppM ``List.take #[mkNatLit 4, cd]) (Lean.mkConst (arm ++ `wire))
      let wireRoute ← elabTermAndSynthesize route none
      let wireArgs := #[← elabTermAndSynthesize fits (some fitTy), ← elabTermAndSynthesize header (some headerTy), wireRoute]
      let reads ← elabTermAndSynthesize (← `($(fieldId dispatch `reads) (p := $program) (by solcore_extension) $cb)) none
      withLocalDeclsDND #[(`fits, fitTy), (`header, headerTy), (`route, ← inferType wireRoute)] fun rs => do
        let pr ← withErasedFVars wireOnly do
          let pr ← via (← exprToSyntax rs[0]!) (← exprToSyntax rs[1]!) (← exprToSyntax rs[2]!)
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars pr
        let exactCall ← finish (pr.replaceFVars rs wireArgs)
        let guards := rs.extract 0 2 ++ (if nonpayable then #[hs[1]!] else #[])
        let params := (← parameters pr) ++ hs.extract endClean hs.size
        let readCall ← readEntry arm reads s rs[2]! (← instantiateMVars target) pr guards values params
        return { exactCall with reads := some readCall }

elab "solcore_entry " cert:ident "[" row:str "]" " using " spec:ident " as " result:ident : command => do
  liftTermElabM <| withoutErrToSorry do
    let lift ← liftMethod cert (mkIdentFrom row (Name.mkSimple row.getString)) spec (withReads := true)
    let name := (← getCurrNamespace) ++ result.getId
    Load.addFact name lift.type lift.proof
    if let some (type, proof) := lift.reads then Load.addFact (name ++ `reads) type proof

/-- Close an entry goal by `solcore_entry`'s lift of `spec` through the row, or apply it and leave
the premises it does not discharge. -/
elab "solcore_entry_apply " cert:ident "[" row:str "]" " using " spec:ident : tactic => withMainContext do
  let ⟨type, proof, _⟩ ← liftMethod cert (mkIdentFrom row (Name.mkSimple row.getString)) spec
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
