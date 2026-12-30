import Solcore.Prove.Tactic.Apart
import Solcore.Prove.Tactic.Report

/-!
# A function's outcomes, path by path

`solcore_outcomes A` runs the function prepared as `A` (`solcore_prepare`) on symbolic
arguments and adds, for each path the run finds, what the path ends in, with proofs from the run:

* `A.final s x₁ … xₙ` (`A.final_i` when several paths return): the EVM state a returning path
  ends in, as the run computes it from the state `s`;
* `A.returns_law` / `A.reverts_i_law`: the path's `CallOutcome` from any heap `h`;
* `A.returns` / `A.reverts_i`: its `Returns` or `Reverts` from every heap at the state `s`.

Each is one conditional theorem for one path. Nothing here proves that the paths' conditions
cover every input, and a parameter's form decides which arguments the statements speak about.

The run is `solcore_run`'s `simp` on the call's outcome. Where it stops on a condition, it splits:
the condition of an `if`, a `decide p` (from a comparison, a checked operation or `require`; the
definitions it is passed to are unfolded on both sides), or a read of a mapping's entry after a
write at another key of the same mapping (`mapSlot b k₂ = mapSlot b k₁` or `≠`). The failing
side comes first; `c1 … ck` are the conditions of a path in the order the run meets them.

`assuming [t₁, …]` adds each premise `tᵢ : Evm.State → Prop` at the body's initial state to every
path's law and result, after `apart` and before `c1 … ck`. A premise may name the parameters,
and the run uses it as a path condition, including as an instance a law needs.

A read past a write needs the two slots apart. With a contract's premise (`apartPremises`,
std's `solcore_apart`), a fact that a mapping's entry is apart from another slot, which no
hypothesis gives, comes from the premise: a path that needs one has the premise
`apart : Apart [entries]` at the entries it read or wrote. With no premise, the run's own
discharger takes those facts.

A parameter of type `T` is written `form x` with the form registered for `T`
(`solcore_parameter_form`, std registers `uint256` and `address`); `word` and `bool` are
`.word x` and `.bool x`. Every run takes the facts registered by `with fact` for all forms
before the facts in `using [...]`, so it reads literals in those forms too.

`solcore_outcomes C["m"] as A …` prepares the method first, as `solcore_prepare` does.
`solcore_outcomes?` also prints the number of paths the run finds, the steps it took and each
path's declarations.

The search allows 64 steps on one path and `solcore.outcomes.maxSteps` steps over all paths
(128 unless set). The command checks `maxHeartbeats` during the search and while building the
declarations. Each bound fails with a message that names it. Heartbeats count allocations, so
these bounds do not limit elapsed time.

The tutorial Vault's methods are derived. In `tests/proofs/outcomes`, `solcore_outcomes` also
derives the outcomes of the ERC20 example's `transferFrom` from laws for `caller`, `myrevert`
and `myrequire`. When the run reads `balances[dst]` after writing `balances[src]`, it splits
on whether the slots are equal. The example's `Main/Transfer.lean` states the results by hand.
-/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Tactic
open Eval SourceSemantics Dynamic
open Core (Word)

register_option solcore.outcomes.maxSteps : Nat := {
  defValue := 128
  descr := "the most steps (runs of `simp`) `solcore_outcomes` takes over all paths of a function"
}

register_option solcore.outcomes.stopTerm : Bool := {
  defValue := false
  descr := "show the whole term where `solcore_outcomes` stops"
}

/-- A parameter's form `form x` and the optional fact that puts a constructor value in it. -/
structure ParameterForm where
  type : Expr
  form : Name
  fact? : Option Name

initialize parameterForms : SimplePersistentEnvExtension ParameterForm (Array ParameterForm) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[] }

/-- Write a parameter of the type `T` as `form x` in the statements `solcore_outcomes` adds.
The optional `with fact` gives every run a theorem rewriting constructor values to `form x`
before the facts in `using [...]`. -/
syntax "solcore_parameter_form " term " => " ident (" with " ident)? : command

open Command in
elab_rules : command
  | `(solcore_parameter_form $ty => $form:ident $[with $fact:ident]?) => liftTermElabM do
    let type ← Term.elabTermEnsuringType ty (mkConst ``TypeSystem.Ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasFVar || type.hasMVar then throwErrorAt ty "expected a closed type"
    let name ← realizeGlobalConstNoOverloadWithInfo form
    let .forallE _ _ result _ := (← getConstInfo name).type |
      throwErrorAt form "expected a function to `Value`"
    unless result.isConstOf ``Value do throwErrorAt form "expected a function to `Value`"
    let fact? ← fact.mapM fun id => do
      let expected := m!"expected a theorem whose conclusion is an equation with right side `{form.getId} w`"
      let n ← realizeGlobalConstNoOverloadWithInfo id
      let info ← getConstInfo n
      unless info.isTheorem do throwErrorAt id expected
      forallTelescope info.type fun _ conclusion => do
        let some (_, _, rhs) := conclusion.consumeMData.eq? | throwErrorAt id expected
        unless rhs.consumeMData.isAppOfArity name 1 do throwErrorAt id expected
        return n
    modifyEnv (parameterForms.addEntry · ⟨type, name, fact?⟩)

namespace Paths

/-! ## Slot facts -/

/-- A slot fact a run took from the premise: an entry against a field's slot, or two entries.
`app` is the stand-in's application in the run's proof. -/
inductive Use where
  | field (app b k x : Expr)
  | entries (app b₁ k₁ b₂ k₂ differ : Expr)

def Use.app : Use → Expr
  | .field a .. => a
  | .entries a .. => a

def Use.pairs : Use → Array (Expr × Expr)
  | .field _ b k _ => #[(b, k)]
  | .entries _ b₁ k₁ b₂ k₂ _ => #[(b₁, k₁), (b₂, k₂)]

/-- The contract's premise during a run: its name, hash and field count, and two stand-ins,
local hypotheses that each path's proof trades for the premise at its own entries. -/
structure Sep where
  premise : Name
  hash : Expr
  fields : Nat
  onField : Expr
  onEntries : Expr

def wordType : Expr := mkConst ``Core.Word
def pairType : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) wordType wordType
def pairOf (b k : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) wordType wordType b k

def listExpr (α : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) α
  | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) α x (listExpr α xs)

/-- The `i`-th item and its membership proof. Reuse the tails of the list made by `listExpr`
so that all the proofs share the list in the premise. -/
def memberProof (α : Expr) : Nat → Expr → MetaM (Expr × Expr)
  | 0, .app (.app _ x) rest => return (x, mkApp3 (mkConst ``List.Mem.head [Level.zero]) α x rest)
  | i + 1, .app (.app _ x) rest => do
    Core.checkSystem "solcore_outcomes"
    let (target, inner) ← memberProof α i rest
    return (target, mkApp5 (mkConst ``List.Mem.tail [Level.zero]) α target x rest inner)
  | _, _ => throwError "solcore_outcomes: an entry is not listed"

def hashed? (hash e : Expr) : Option (Expr × Expr) := do
  let .app (.app f b) k := e | none
  guard (!f.isApp && f == hash)
  return (b, k)

-- A head is itself a subterm. Looking for it directly avoids walking every application spine.
def mentions (hash e : Expr) : Bool := !hash.isApp && hash.occurs e

/-- `decide prop` reduces to `true`, for a closed `prop`. -/
def holds (prop : Expr) : MetaM Bool := do
  if prop.hasFVar || prop.hasMVar then return false
  try
    let r ← withAtLeastTransparency .default <| whnf (← mkDecide prop)
    return r.isConstOf ``Bool.true
  catch _ => return false

def below (sep : Sep) (x : Expr) : MetaM Bool := do
  if mentions sep.hash x then return false
  holds (← mkLt (← mkAppM ``Fin.val #[x]) (mkNatLit sep.fields))

inductive Verdict where
  | proved (proof : Expr)
  | open
  | other

def sides? (goal : Expr) : Option (Expr × Expr) :=
  match goal.ne? with
  | some (_, x, y) => some (x, y)
  | none => goal.not?.bind fun p => p.eq?.map fun (_, x, y) => (x, y)

/-- A slot fact `x ≠ y` with a hashed slot on a side: a hypothesis (matched up to reducible
unfolding, so that a hashed slot is never unfolded), or a stand-in, recorded in `used`. Two
entries are apart when their bases are (`decide` on two closed bases with no hash in them, or
recursively) or a hypothesis sets their keys apart. -/
def slotFact (sep : Sep) (used : IO.Ref (Array Use)) : Nat → Expr → Expr → MetaM Verdict
  | 0, _, _ => return .open
  | fuel + 1, x, y => do
    unless mentions sep.hash x || mentions sep.hash y do return .other
    if let some d ← withReducible (findLocalDeclWithType? (← mkAppM ``Ne #[x, y])) then
      return .proved (mkFVar d)
    if let some d ← withReducible (findLocalDeclWithType? (← mkAppM ``Ne #[y, x])) then
      return .proved (← mkAppM ``Ne.symm #[mkFVar d])
    match hashed? sep.hash x, hashed? sep.hash y with
    | some (b, k), none =>
      unless ← below sep y do return .open
      let app := mkApp3 sep.onField b k y
      used.modify (·.push (.field app b k y))
      return .proved app
    | none, some (b, k) =>
      unless ← below sep x do return .open
      let app := mkApp3 sep.onField b k x
      used.modify (·.push (.field app b k x))
      return .proved (← mkAppM ``Ne.symm #[app])
    | some (b₁, k₁), some (b₂, k₂) =>
      let bases ← do
        if !mentions sep.hash b₁ && !mentions sep.hash b₂ && (← holds (← mkAppM ``Ne #[b₁, b₂])) then
          pure (some (← mkDecideProof (← mkAppM ``Ne #[b₁, b₂])))
        else match ← slotFact sep used fuel b₁ b₂ with
          | .proved d => pure (some d)
          | _ => pure none
      let differ ← match bases with
        | some d => pure (some (← mkAppOptM ``EntriesApart.pair_of_base
            #[some b₁, some k₁, some b₂, some k₂, some d]))
        | none =>
          if let some d ← withReducible (findLocalDeclWithType? (← mkAppM ``Ne #[k₁, k₂])) then
            pure (some (← mkAppOptM ``EntriesApart.pair_of_key
              #[some b₁, some k₁, some b₂, some k₂, some (mkFVar d)]))
          else pure none
      let some differ := differ | return .open
      let app := mkAppN sep.onEntries #[b₁, k₁, b₂, k₂, differ]
      used.modify (·.push (.entries app b₁ k₁ b₂ k₂ differ))
      return .proved app
    | none, none => return .open

/-! ## The run -/

structure Setup where
  ctx : Simp.Context
  simprocs : Simp.SimprocsArray
  wrapper : Lean.Elab.Tactic.Simp.DischargeWrapper
  sep? : Option Sep
  vars : Array FVarId
  /-- The steps taken over all paths so far. -/
  steps : IO.Ref Nat

structure Path where
  /-- The term the last condition was taken from. -/
  site : Option Expr := none
  /-- The premises common to all paths, kept apart from the numbered conditions of splits. -/
  assumed : Array Expr := #[]
  conds : Array Expr := #[]
  unfolds : Array Name := #[]
  uses : Array Use := #[]

/-- One `simp` over `e` with the run's sets, the path's conditions and its unfoldings. With a
premise, a slot fact with a hashed side comes from a hypothesis or the premise, or stays open,
and `decide` compares only slots with no hash in them; with none, the run's discharger takes it. -/
def simpPath (s : Setup) (path : Path) (e : Expr) : TacticM (Simp.Result × Array Use) := do
  let mut extra : SimpTheorems := {}
  for c in path.assumed ++ path.conds do
    extra ← extra.add (.fvar c.fvarId!) #[] c
    extra ← addFoldedFact extra (.fvar c.fvarId!) #[] c false s.ctx.indexConfig
  for n in path.unfolds do extra ← extra.addDeclToUnfold n
  let ctx := s.ctx.setSimpTheorems (s.ctx.simpTheorems.push extra)
  let used ← IO.mkRef #[]
  let r ← s.wrapper.with fun base? => do
    let disch : Simp.Discharge := fun goal => do
      let verdict ← match s.sep?, sides? (← instantiateMVars goal) with
        | some sep, some (x, y) => slotFact sep used 3 x y
        | _, _ => pure Verdict.other
      match verdict with
      | .proved p => return some p
      | .open => return none
      | .other => match base? with
        | some base => base goal
        | none => return none
    return (← simp e ctx s.simprocs (some disch)).1
  return (r, ← used.get)

inductive Decision where
  | prop (p : Expr) (unfolds : Array Name)
  | alias (eq read : Expr)
  | unfold (f : Name)

/-- A definition whose body branches (`if`, `cond`, a `match`). -/
def branches (f : Name) : MetaM Bool := do
  let some (.defnInfo d) := (← getEnv).find? f | return false
  lambdaTelescope d.value fun _ body => do
    let some n := body.getAppFn.constName? | return false
    return n == ``ite || n == ``dite || n == ``cond || (← isMatcher n)

/-- The read `(sstore (hash b k₁) v t).storage (hash b k₂)`, as `hash b k₂ = hash b k₁`. -/
def aliasRead? (hash t : Expr) : Option Expr := do
  guard (t.isAppOfArity ``Evm.State.storage 2 && !t.hasLooseBVars)
  let w := t.appFn!.appArg!
  guard (w.isAppOfArity ``Evm.sstore 3)
  let k := w.getAppArgs[0]!
  let (b, k₁) ← hashed? hash k
  let (b', k₂) ← hashed? hash t.appArg!
  guard (b == b' && k₁ != k₂)
  return mkApp3 (mkConst ``Eq [Level.one]) wordType t.appArg! k

/-- The first subterm of `e`, outermost first, that the run's `simp` rewrites and `test` accepts:
none inside a `match`'s motive or alternatives, an instance, a proof, a callee's fresh cells
(`freshCells`) or a waiting bind or map (which the run leaves as they are), none with a loose
bound variable. -/
def firstRewritten? (e : Expr) (test : Expr → MetaM Bool) : MetaM (Option Expr) := do
  let found ← IO.mkRef (none : Option Expr)
  let skip ← IO.mkRef (∅ : Std.HashSet Expr)
  e.forEach' fun t => do
    if (← found.get).isSome || (← skip.get).contains t then return false
    Core.checkSystem "solcore_outcomes"
    let fn := t.getAppFn
    if let some f := fn.constName? then
      if f == ``freshCells || f == ``Bind.bind || f == ``Functor.map then return false
      let args := t.getAppArgs
      if let some info ← getMatcherInfo? f then
        if h : info.getMotivePos < args.size then skip.modify (·.insert args[info.getMotivePos])
        for i in [info.getFirstAltPos:info.getFirstAltPos + info.numAlts] do
          if h : i < args.size then skip.modify (·.insert args[i])
      else
        let params := (← getFunInfoNArgs fn args.size).paramInfo
        for i in [:params.size] do
          if h : i < args.size then
            if params[i]!.isInstImplicit || params[i]!.isProp then skip.modify (·.insert args[i])
    if !t.hasLooseBVars && t.isApp && (← test t) then
      found.set (some t)
      return false
    return true
  found.get

/-- Conditions can share subterms with one another. Keep the answers for one fixed predicate
across all its queries, and check the command's budget as the cache grows. -/
private def mkFVarTest (p : FVarId → Bool) : MetaM (Expr → MetaM Bool) := do
  let cache ← IO.mkRef (∅ : Std.HashMap Meta.Sym.ExprPtr Bool)
  let rec visit (e : Expr) : MetaM Bool := do
    if !e.hasFVar then return false
    let key : Meta.Sym.ExprPtr := ⟨e⟩
    if let some answer := (← cache.get).get? key then return answer
    Core.checkSystem "solcore_outcomes"
    let answer ← match e with
      | .fvar x => pure (p x)
      | .app f a | .lam _ f a _ | .forallE _ f a _ => visit f <||> visit a
      | .letE _ t v b _ => visit t <||> visit v <||> visit b
      | .mdata _ b | .proj _ _ b => visit b
      | _ => pure false
    cache.modify (·.insert key answer)
    return answer
  return visit

/-- Where the run stopped: a mapping read first; else a definition that branches, applied to a
`bool` literal (a condition the path already decided), to unfold; else the first `if` or
`decide` (outermost, before its arguments) whose condition reads the state or a parameter. -/
def decision? (s : Setup) (done : Array Name) (e : Expr) : MetaM (Option Decision) := do
  if let some sep := s.sep? then
    if let some t ← firstRewritten? e (fun t => pure (aliasRead? sep.hash t).isSome) then
      return (aliasRead? sep.hash t).map (.alias · t)
  let done := Std.HashSet.ofArray done
  let decided (u : Expr) : MetaM Bool := do
    unless u.getAppArgs.any (fun a => a.isConstOf ``Bool.true || a.isConstOf ``Bool.false) do
      return false
    let some f := u.getAppFn.constName? | return false
    return !done.contains f && (← branches f)
  if let some u ← firstRewritten? e decided then return some (.unfold u.getAppFn.constName!)
  let reads ← mkFVarTest (Std.HashSet.ofArray s.vars).contains
  let condition (t : Expr) : MetaM Bool := do
    if t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 then return ← reads t.getAppArgs[1]!
    if t.isAppOfArity ``Decidable.decide 2 then return ← reads t.getAppArgs[0]!
    return false
  let some t ← firstRewritten? e condition |
    -- A `match` over a `bool` parameter: split on its value.
    let used ← IO.mkRef (∅ : Std.HashSet FVarId)
    e.forEach' fun u => do
      if !u.hasFVar then return false
      Core.checkSystem "solcore_outcomes"
      if let .fvar x := u then used.modify (·.insert x)
      return true
    for x in s.vars do
      if (← used.get).contains x && (← x.getType).isConstOf ``Bool then
        return some (.prop (← mkEq (mkFVar x) (mkConst ``Bool.true)) #[])
    return none
  if t.isAppOfArity ``Decidable.decide 2 then
    let heads ← IO.mkRef (#[] : Array Name)
    let seen ← IO.mkRef (∅ : Std.HashSet Name)
    e.forEach' fun u => do
      Core.checkSystem "solcore_outcomes"
      -- The walk visits the function before the argument, including every shorter application.
      if u.isApp && u.appArg! == t then
        if let some f := u.getAppFn.constName? then
          unless ← seen.modifyGet (·.containsThenInsert f) do
            if ← branches f then heads.modify (·.push f)
      return true
    let p := t.getAppArgs[0]!
    return some (.prop (p.not?.getD p) (← heads.get))
  let c := t.getAppArgs[1]!
  return some (.prop (c.not?.getD c) #[])

/-- `some (result, ⟨cells, state⟩)`. -/
def leaf? (h e : Expr) : Option (Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``Option.some 2)
  let pair := e.appArg!.consumeMData
  guard (pair.isAppOfArity ``Prod.mk 4)
  let heap := pair.appArg!.consumeMData
  if heap.isAppOfArity ``Heap.mk 2 then return (pair.appFn!.appArg!, heap.appFn!.appArg!, heap.appArg!)
  if heap == h then return (pair.appFn!.appArg!, mkApp (mkConst ``Heap.cells) h, mkApp (mkConst ``Heap.evm) h)
  none

def isEvmOf (h t : Expr) : Bool :=
  t.isAppOfArity ``Heap.evm 1 && t.appArg! == h || (match t with | .proj ``Heap 1 x => x == h | _ => false)

def isCellsOf (h t : Expr) : Bool :=
  t.isAppOfArity ``Heap.cells 1 && t.appArg! == h || (match t with | .proj ``Heap 0 x => x == h | _ => false)

/-- Only open terms can match a heap projection or a stand-in. Cache by identity so that
rewriting a shared proof preserves its sharing, including the function part of applications. -/
private def replaceOpen (e : Expr) (f? : Expr → Option Expr) : CoreM Expr :=
  (visit e).run
where
  visit (t : Expr) : MonadCacheT Meta.Sym.ExprPtr Expr CoreM Expr :=
    if !t.hasFVar then pure t else
    checkCache (Meta.Sym.ExprPtr.mk t) fun _ => do
      Core.checkSystem "solcore_outcomes"
      if let some r := f? t then return r
      match t with
      | .app f a => return t.updateApp! (← visit f) (← visit a)
      | .lam _ d b _ => return t.updateLambdaE! (← visit d) (← visit b)
      | .forallE _ d b _ => return t.updateForallE! (← visit d) (← visit b)
      | .letE _ d v b _ => return t.updateLetE! (← visit d) (← visit v) (← visit b)
      | .mdata _ b => return t.updateMData! (← visit b)
      | .proj _ _ b => return t.updateProj! (← visit b)
      | _ => return t

def atState (h s e : Expr) : CoreM Expr :=
  replaceOpen e fun t => if isEvmOf h t then some s else none

/-- The bytes a fault reverts with (`revertData?`), read off the fault's term. -/
def revertBytes? (reason : Expr) : MetaM (Option Expr) := do
  let reason := reason.consumeMData
  if reason.isAppOfArity ``SemanticFault.halted 1 then
    let halt := reason.appArg!.consumeMData
    if halt.isAppOfArity ``Evm.Halt.revert 1 then return some halt.appArg!
  let r ← withReducible <| whnf (mkApp (mkConst ``revertData?) reason)
  let r ← whnfD r
  return r.app1? ``Option.some

/-- A path's declarations as closed terms; for a returning path, over the final state's
function `F`. -/
structure Leaf where
  returns : Bool
  finalFn? : Option Expr
  lawType : Expr
  lawValue : Expr
  resultType : Expr

structure Target where
  alias : String
  p : Expr
  ext : Expr
  params : Array Expr
  h : Expr
  call : Expr
  body : Expr
  dict : Expr
  args : Expr
  ctx : Simp.Context

/-- A path's proof with each stand-in traded for the premise `apart` at the path's entries. -/
def tradeStandIns (sep : Sep) (apart entries : Expr) (pairs : Array (Expr × Expr))
    (uses : Array Use) (proof : Expr) : MetaM Expr := do
  let n := mkNatLit sep.fields
  let mut members : Std.HashMap (Expr × Expr) Expr := {}
  for pr in pairs do
    let (_, m) ← memberProof pairType members.size entries
    members := members.insert pr m
  let member (b k : Expr) : MetaM Expr := do
    let some m := members.get? (b, k) | throwError "solcore_outcomes: an entry is not listed"
    return m
  -- A difference proof can use earlier facts. Keep the first proof for each application.
  let mut table : ExprMap Expr := {}
  for u in uses do
    Core.checkSystem "solcore_outcomes"
    match u with
    | .field app b k x =>
      let below ← mkDecideProof (← mkLt (← mkAppM ``Fin.val #[x]) n)
      table := table.insertIfNew app (mkAppN (mkConst ``EntriesApart.ne_field)
        #[sep.hash, n, entries, apart, b, k, x, ← member b k, below])
    | .entries app b₁ k₁ b₂ k₂ differ =>
      let differ ← replaceOpen differ table.get?
      table := table.insertIfNew app (mkAppN (mkConst ``EntriesApart.ne)
        #[sep.hash, n, entries, apart, b₁, k₁, b₂, k₂, ← member b₁ k₁, ← member b₂ k₂, differ])
  let proof ← replaceOpen proof table.get?
  let usesStandIn ← mkFVarTest fun x => x == sep.onField.fvarId! || x == sep.onEntries.fvarId!
  if ← usesStandIn proof then
    throwError "solcore_outcomes: a slot fact of the run is not from the premise"
  return proof

def leafTerms (sep? : Option Sep) (tgt : Target) (path : Path) (e prf : Expr) : TacticM Leaf := do
  Core.checkSystem "solcore_outcomes"
  let h := tgt.h
  let some (r, cells, state) := leaf? h e | throwError "solcore_outcomes: a path ends in{indentExpr e}"
  let cellList ← mkAppM ``List #[mkConst ``Cell]
  let (fresh, prf) ← do
    if cells.isAppOfArity ``HAppend.hAppend 6 && isCellsOf h cells.appFn!.appArg! then
      pure (cells.appArg!, prf)
    else if isCellsOf h cells then
      let motive ← withLocalDeclD `c cellList fun c => do
        mkLambdaFVars #[c] (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[r, ← mkAppM ``Heap.mk #[c, state]]])
      let step ← mkCongrArg motive (← mkEqSymm (← mkAppM ``List.append_nil #[cells]))
      pure (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Cell), ← mkEqTrans prf step)
    else throwError "solcore_outcomes: a path ends at cells that are not the caller's{indentExpr cells}"
  let returns := r.isAppOfArity ``Except.ok 3
  let reason? := do
    guard (r.isAppOfArity ``Except.error 3 && r.appArg!.isAppOfArity ``Stop.fault 1)
    return r.appArg!.appArg!
  unless returns || reason?.isSome do throwError "solcore_outcomes: a path ends in{indentExpr r}"
  let mut pairs : Array (Expr × Expr) := #[]
  let mut seen : Std.HashSet (Expr × Expr) := {}
  for u in path.uses do
    Core.checkSystem "solcore_outcomes"
    for pr in u.pairs do
      let (listed, seen') := seen.containsThenInsert pr
      seen := seen'
      unless listed do pairs := pairs.push pr
  let entries := listExpr pairType (pairs.map fun (b, k) => pairOf b k).toList
  let finish (apart? : Option Expr) : TacticM Leaf := do
    let proof ← match sep?, apart? with
      | some sep, some apart => tradeStandIns sep apart entries pairs path.uses prf
      | _, _ => pure prf
    let premises := apart?.toArray ++ path.assumed ++ path.conds
    let paramTypes ← tgt.params.mapM fun x => inferType x
    let fType ← mkArrow (mkConst ``Evm.State) (← paramTypes.foldrM (fun t acc => mkArrow t acc) (mkConst ``Evm.State))
    withLocalDeclD `s (mkConst ``Evm.State) fun s => withLocalDeclD `F fType fun F => do
      let readsHeap ← mkFVarTest (· == h.fvarId!)
      let checked (t : Expr) : MetaM Expr := do
        let value ← atState h s t
        if ← readsHeap value then
          throwError "solcore_outcomes: a path's outcome reads the caller's cells{indentExpr t}"
        return value
      let result ← checked r
      let finalState ← checked state
      let stateAt (st : Expr) := mkAppN F (#[st] ++ tgt.params)
      let initial := mkApp (mkConst ``Heap.evm) h
      let lawState ← if returns then pure (stateAt initial) else atState h initial state
      Core.checkSystem "solcore_outcomes"
      let outcome ← mkAppM ``EvalM.outcome #[tgt.call, h]
      let motive ← withLocalDeclD `fresh cellList fun c => do
        let heap := mkApp2 (mkConst ``Heap.mk) (← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Heap.cells) h, c]) lawState
        mkLambdaFVars #[c] (← mkEq outcome (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[r, heap]]))
      let witness := mkApp4 (mkConst ``Exists.intro [Level.one]) cellList motive fresh proof
      let lawBinders := #[tgt.p, tgt.ext] ++ tgt.params ++ #[h] ++ premises
      let lawType ← mkForallFVars lawBinders
        (mkAppN (mkConst ``CallOutcome) #[mkConst ``Value, tgt.call, h, r, lawState])
      let lawValue ← mkLambdaFVars lawBinders
        (mkAppN (mkConst ``callOutcome_of_append) #[mkConst ``Value, tgt.call, h, r, lawState, witness])
      Core.checkSystem "solcore_outcomes"
      let body ← match reason? with
        | none => pure (mkAppN (mkConst ``Returns)
            #[tgt.p, tgt.body, tgt.dict, tgt.args, s, result.appArg!, stateAt s])
        | some reason =>
          let bytes ← revertBytes? reason
          let some bytes := bytes |
            throwError "solcore_outcomes: a path faults with no revert bytes{indentExpr reason}"
          pure (mkAppN (mkConst ``Reverts) #[tgt.p, tgt.body, tgt.dict, tgt.args, s, ← atState h s bytes])
      let inner ← atState h s (← mkForallFVars premises body)
      if ← readsHeap inner then
        throwError "solcore_outcomes: a path's condition reads the caller's cells{indentExpr inner}"
      let resultType ← mkForallFVars (#[tgt.p, tgt.ext] ++ tgt.params ++ #[s]) inner
      let close (e : Expr) : MetaM Expr := if returns then mkLambdaFVars #[F] e else pure e
      let finalFn? ← if returns then some <$> mkLambdaFVars (#[s] ++ tgt.params) finalState
        else pure none
      return { returns, finalFn?, lawType := ← close lawType, lawValue := ← close lawValue,
               resultType := ← close resultType }
  let leaf ← match sep? with
    | some sep =>
      if pairs.isEmpty then finish none
      else withLocalDeclD `apart (mkApp (mkConst sep.premise) entries) fun apart => finish (some apart)
    | none => finish none
  Core.checkSystem "solcore_outcomes"
  return leaf

/-- The two sides of a split, the failing one first: `¬p` (`≠` for an equation, `x = false` for
a `bool` `x = true`) and `p`. An equation between a parameter and a term over the state holds
with the parameter on the right, so that the run rewrites to the parameter. -/
def sidesOf (vars : Array FVarId) (p : Expr) : MetaM (Expr × Expr) := do
  let some (_, a, b) := p.eq? | return (mkNot p, p)
  if b.isConstOf ``Bool.true then return (← mkEq a (mkConst ``Bool.false), p)
  let param (x : Expr) := x.isFVar && vars.contains x.fvarId!
  let neg ← mkAppM ``Ne #[a, b]
  if param a && !param b && b.hasFVar then return (neg, ← mkEq b a)
  return (neg, p)

/-- The term at a stop, or the line saying how to see it. -/
private def stopTerm (e : Expr) (hidden : String := "") : MetaM MessageData := do
  if solcore.outcomes.stopTerm.get (← getOptions) then return indentExpr e
  return m!"{hidden}\nSet `solcore.outcomes.stopTerm` to `true` to see the whole term."

/-- Run on from `e` (proved equal to the call's outcome by `prf`), splitting where the run
stops, and collect each path's declarations in `leaves`. `split` says that the path's last
condition was just added; it must move the run. An unfolding that does not is passed over.
The search is bounded: 64 steps on one path, `solcore.outcomes.maxSteps` steps over all paths,
and the command's `maxHeartbeats`. -/
def explore (s : Setup) (tgt : Target) (leaves : IO.Ref (Array Leaf)) :
    Nat → Bool → Path → Expr → Expr → TacticM Unit
  | 0, _, _, _, _ => throwError "solcore_outcomes: more than 64 steps on one path"
  | fuel + 1, split, path, e, prf => do
    Core.checkSystem "solcore_outcomes"
    let taken ← s.steps.modifyGet fun n => (n + 1, n + 1)
    let limit := solcore.outcomes.maxSteps.get (← getOptions)
    if taken > limit then
      throwError "solcore_outcomes: more than {limit} steps over all paths (`solcore.outcomes.maxSteps`)"
    let (r, used) ← simpPath s path e
    if split && r.expr == e then
      let c ← inferType path.conds.back!
      let site := (path.site.filter (· != e)).map (m!"\nat{indentExpr ·}") |>.getD m!""
      let tail ← stopTerm e " this term."
      throwError "solcore_outcomes: the condition{indentExpr c}{site}\ndoes not move the run past{tail}"
    let prf ← match r.proof? with
      | some q => mkEqTrans prf q
      | none => pure prf
    let path := { path with uses := path.uses ++ used }
    let e := (← instantiateMVars r.expr).consumeMData
    if (leaf? tgt.h e).isSome then
      let leaf ← leafTerms s.sep? tgt path e prf
      leaves.modify (·.push leaf)
      return
    let some d ← decision? s path.unfolds e | do
      let report ← match ← Report.reportOutcome tgt.alias e with
        | .ok piece => pure m!"{piece}{← stopTerm e}"
        | .error reason => pure m!"{reason}{indentExpr e}"
      throwError "solcore_outcomes: the run stops at a term with no condition to split on\n{report}"
    if let .unfold f := d then
      explore s tgt leaves fuel false { path with unfolds := path.unfolds.push f } e prf
      return
    let site := match d with
      | .alias _ read => read
      | _ => e
    let (neg, pos, unfolds) ← match d with
      | .prop p unfolds => do let (n, q) ← sidesOf s.vars p; pure (n, q, unfolds)
      | .alias eq _ => do
        let some (_, a, b) := eq.eq? | throwError "solcore_outcomes: expected a slot equation"
        pure (← mkAppM ``Ne #[a, b], eq, #[])
      | .unfold _ => throwError "solcore_outcomes: expected a condition"
    let unfolds := unfolds.foldl (fun acc n => if acc.contains n then acc else acc.push n) path.unfolds
    let name := Name.mkSimple s!"c{path.conds.size + 1}"
    for side in [neg, pos] do
      withLocalDeclD name side fun c =>
        explore s tgt leaves fuel true { path with conds := path.conds.push c, unfolds, site } e prf

end Paths

open Paths

/-- A prepared body's parameters: each name, its form in a statement and the form's domain. -/
def parametersOf (A : Name) : MetaM (Array (Name × Expr × Expr)) := do
  let some (_, _, inputs) := (← getConstInfo (A ++ `inputs)).type.eq? |
    throwError "solcore_outcomes: expected the inputs fact {A ++ `inputs}"
  let forms := parameterForms.getState (← getEnv)
  let builtin (b : Name) := mkApp (mkConst ``TypeSystem.Ty.constructor)
    (mkApp (mkConst ``TypeSystem.TypeConstructorId.builtin) (mkConst b))
  let known : Array (Expr × Expr × Expr) :=
    #[(builtin ``TypeSystem.BuiltinType.word, mkConst ``Value.word, wordType),
      (builtin ``TypeSystem.BuiltinType.bool, mkConst ``Value.bool, mkConst ``Bool)]
  let mut out := #[]
  for binder in ← Helpers.listLiteral (← loadedTerm inputs) do
    let name ← whnfD (mkApp (mkConst ``Frontend.SourceInference.TypedBinder.name) binder)
    let .lit (.strVal name) := name | throwError "solcore_outcomes: expected a parameter name{indentExpr name}"
    let scheme ← whnfD (mkApp (mkConst ``Frontend.SourceInference.TypedBinder.scheme) binder)
    let ty ← whnfD (← mkProjection scheme `body)
    let mut found : Option (Expr × Expr) := none
    for (t, form, domain) in known do
      if found.isNone && (← withAtLeastTransparency .default (isDefEq ty t)) then found := some (form, domain)
    for entry in forms do
      if found.isNone && (← withAtLeastTransparency .default (isDefEq ty entry.type)) then
        let .forallE _ domain _ _ := (← getConstInfo entry.form).type | continue
        found := some (mkConst entry.form, domain)
    let some (form, domain) := found |
      throwError "solcore_outcomes: no form for the parameter {name} of type{indentExpr ty}\nregister one with `solcore_parameter_form`"
    out := out.push (Name.mkSimple name, form, domain)
  return out

/-- The contract a body was prepared from (`C["m"]`), if any. -/
def contractOf? (A : Name) : MetaM (Option Name) := do
  let some info := (← getEnv).find? (A ++ `sourceFunction) | return none
  let some (_, lhs, _) := info.type.eq? | return none
  return lhs.getAppArgs[0]?.bind (·.constName?)

/-- A premise in `assuming`, with the parameters in scope but before the caller's heap. -/
private def elabAssumed (g : Term) : TermElabM Expr := Term.withoutErrToSorry do
  let stateProp ← mkArrow (mkConst ``Evm.State) (mkSort Level.zero)
  let fn ← Term.elabTermEnsuringType g (some stateProp)
  Term.synthesizeSyntheticMVarsNoPostponing
  let fn ← instantiateMVars fn
  if fn.hasMVar then
    throwErrorAt g "solcore_outcomes: the premise has an unassigned part{indentExpr fn}"
  return fn

/-- Run the function prepared as `alias` path by path and add each path's declarations. -/
def outcomes (alias : Ident) (premise? : Option Name) (assumed : Array Term)
    (facts : Array (TSyntax ``Parser.Tactic.simpLemma)) (print : Bool) : TermElabM Unit := do
  let A := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom alias (alias.getId ++ `body))).getPrefix
  let some entry := (prepared.getState (← getEnv)).find? A | throwErrorAt alias "no prepared body {A}"
  unless entry.function do
    throwErrorAt alias "solcore_outcomes: {A} is a method of an impl; it takes a function's body"
  let params ← parametersOf A
  let dictDef ← getConstInfo (A ++ `evidence)
  let dict := if dictDef.value!.isAppOf ``List.nil then dictDef.value! else mkConst (A ++ `evidence)
  let leaves ← IO.mkRef (#[] : Array Leaf)
  let steps ← IO.mkRef 0
  withLocalDecl `p .implicit (mkConst ``SourceSemantics.Program) fun p => do
  withLocalDeclD `ext (mkApp2 (mkConst ``Program.Extends) (mkConst entry.base) p) fun ext => do
  withLocalDeclsDND (params.map fun (n, _, d) => (n, d)) fun xs => do
  let predicates ← assumed.mapM elabAssumed
  withLocalDeclD `h (mkConst ``Heap) fun h => do
  let initial := mkApp (mkConst ``Heap.evm) h
  let assumedDecls := predicates.mapIdx fun i fn =>
    (Name.mkSimple s!"premise{i + 1}", (mkApp fn initial).headBeta)
  withLocalDeclsDND assumedDecls fun premises => do
  let args := listExpr (mkConst ``Value) ((xs.zip params).toList.map fun (x, (_, form, _)) => mkApp form x)
  let call := mkAppN (mkConst ``applyFunction) #[p, mkConst (A ++ `instantiation), dict, args]
  let withSep (k : Option Sep → TermElabM Unit) : TermElabM Unit := do
    let some premise := premise? | k none
    let probe ← whnfR (mkApp (mkConst premise) (listExpr pairType []))
    let_expr EntriesApart hash fields _ := probe |
      throwError "solcore_outcomes: expected {premise} to unfold to `EntriesApart hash fields entries`"
    let some fields ← (evalNat fields).run | throwError "solcore_outcomes: expected a closed field count in {premise}"
    let fieldType ← withLocalDeclD `b wordType fun b => withLocalDeclD `k wordType fun k =>
      withLocalDeclD `x wordType fun x => do mkForallFVars #[b, k, x] (← mkAppM ``Ne #[mkApp2 hash b k, x])
    let entriesType ← withLocalDeclD `b₁ wordType fun b₁ => withLocalDeclD `k₁ wordType fun k₁ =>
      withLocalDeclD `b₂ wordType fun b₂ => withLocalDeclD `k₂ wordType fun k₂ => do
        withLocalDeclD `differ (← mkAppM ``Ne #[pairOf b₁ k₁, pairOf b₂ k₂]) fun d => do
          mkForallFVars #[b₁, k₁, b₂, k₂, d] (← mkAppM ``Ne #[mkApp2 hash b₁ k₁, mkApp2 hash b₂ k₂])
    withLocalDeclD `onField fieldType fun onField => withLocalDeclD `onEntries entriesType fun onEntries =>
      k (some { premise, hash, fields, onField, onEntries })
  withSep fun sep? => do
  let goal ← mkFreshExprMVar (mkConst ``True)
  let _ ← Lean.Elab.Tactic.run goal.mvarId! do
    let atP ← preparedAt alias p
    let token (n : Name) := argument atP (atP.entry.body ++ n)
    let rules ← atP.entry.rules.mapM (simpRule atP)
    let forms := parameterForms.getState (← getEnv)
    let registered := (forms.filterMap (·.fact?)).toList.eraseDups.toArray
    let mut more ← registered.mapM fun n => `(Parser.Tactic.simpLemma| $(mkCIdent n):ident)
    for fact in facts do
      -- An explicit use of the same theorem can name it through an open namespace.
      if let `(Parser.Tactic.simpLemma| $id:ident) := fact then
        if (← Term.isLocalIdent? id).isNone then
          let n? ← try some <$> realizeGlobalConstNoOverload id catch _ => pure none
          if n?.any registered.contains then continue
      more := more ++ ((← inlined p fact).getD #[fact])
    let disch ← `(Parser.Tactic.tacticSeq|
      first | assumption | exact $(atP.extension):term | solcore_extension | decide | solcore_premise [$more,*])
    let stx ← `(tactic| simp $(withExplicitRfl noConfig):optConfig (disch := $disch)
      [solcore_eval, solcore_law, $rules,*, $more,*])
    let { ctx, simprocs, dischargeWrapper, .. } ← respelledContext stx (more.map (·.raw))
    let instEq ← Term.elabTerm (← `(applyFunction_of_instance $(← token `instance_eq))) none
    let invoke ← Term.elabTerm
      (← `(invokeBody_of_facts $(← token `covers) $(← token `roots) $(← token `extendsInputs))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let g ← getMainGoal
    let opened ← g.rewrite (← mkAppM ``EvalM.outcome #[call, h]) (← instantiateMVars instEq)
    let entered ← g.rewrite opened.eNew (← instantiateMVars invoke)
    let s : Setup := { ctx, simprocs, wrapper := dischargeWrapper, sep?,
                       vars := #[h.fvarId!] ++ xs.map (·.fvarId!), steps }
    let tgt : Target := { alias := alias.getId.toString, p, ext, params := xs, h, call,
                          body := mkApp (mkConst (A ++ `body)) p, dict, args, ctx }
    explore s tgt leaves 64 false { assumed := premises } (← instantiateMVars entered.eNew)
      (← instantiateMVars (← mkEqTrans opened.eqProof entered.eqProof))
    replaceMainGoal []
  -- Each path's declarations, numbered in run order.
  let all ← leaves.get
  let returning := (all.filter (·.returns)).size
  let mut returned := 0
  let mut reverted := 0
  let mut added := #[]
  for leaf in all do
    Core.checkSystem "solcore_outcomes"
    let (final?, base) ← if leaf.returns then do
        returned := returned + 1
        let suffix := if returning == 1 then "" else s!"_{returned}"
        pure (some (A ++ Name.mkSimple s!"final{suffix}"), Name.mkSimple s!"returns{suffix}")
      else do
        reverted := reverted + 1
        pure (none, Name.mkSimple s!"reverts_{reverted}")
    let atFinal (e : Expr) := match final? with
      | some n => e.beta #[mkConst n]
      | none => e
    if let (some n, some fn) := (final?, leaf.finalFn?) then
      let type ← inferType fn
      addDecl (.defnDecl { name := n, levelParams := [], type, value := fn, hints := .abbrev, safety := .safe })
      enableRealizationsForConst n
      addDocStringCore n s!"The state a returning path of `{A.getString!}` ends in, as its run computes it from `s`."
      added := added.push n
    let law := A ++ base.appendAfter "_law"
    let lawType ← instantiateMVars (atFinal leaf.lawType)
    let lawValue ← instantiateMVars (atFinal leaf.lawValue)
    addDecl (.thmDecl { name := law, levelParams := [], type := lawType, value := lawValue })
    Core.checkSystem "solcore_outcomes"
    added := added.push law
    let result := A ++ base
    let type ← instantiateMVars (atFinal leaf.resultType)
    let goal ← mkFreshExprMVar type
    let (_, g) ← goal.mvarId!.introNP (← forallTelescope type fun xs _ => pure xs.size)
    let _ ← Term.withSynthesize <| Lean.Elab.Tactic.run g do
      evalTactic (← `(tactic| solcore_project $alias:ident [$(mkIdent law):ident $(mkIdent `ext):ident]))
    let value ← instantiateMVars goal
    if value.hasMVar then throwError "solcore_outcomes: {result} is not proved from {law}"
    addDecl (.thmDecl { name := result, levelParams := [], type, value })
    added := added.push result
  Core.checkSystem "solcore_outcomes"
  if print then
    let summary := m!"{all.size} paths in {← steps.get} steps"
    logInfo (MessageData.joinSep (summary :: added.toList.map fun n => MessageData.signature n) "\n")

/-- Add a final state, law and result for each path the run finds of a function prepared as `A`
(`solcore_outcomes A`), or prepare it first (`solcore_outcomes C["m"] as A [in base] [apart Premise]
[assuming [t₁, …]] [at types] [with dictionary] [using [facts]]`). `apart` names the contract's premise
and `using` adds facts to the run. Each `assuming` term has type `Evm.State → Prop` and may name the
parameters. Every law and result takes it at the initial state, and the run uses it as a path
condition, including as an instance a law needs. -/
syntax (name := outcomesCmd) "solcore_outcomes " ident ("[" str "]")? (" as " ident)?
  (" in " ident)? (&" apart " ident)? (&" assuming " "[" term,* "]")? (" at " term)? (" with " term)?
  (" using " "[" Parser.Tactic.simpLemma,* "]")? : command
/-- `solcore_outcomes`, printing the number of paths and steps and each path's declarations. -/
syntax (name := outcomesPrintCmd) "solcore_outcomes? " ident ("[" str "]")? (" as " ident)?
  (" in " ident)? (&" apart " ident)? (&" assuming " "[" term,* "]")? (" at " term)? (" with " term)?
  (" using " "[" Parser.Tactic.simpLemma,* "]")? : command

open Command in
def outcomesCommand (print : Bool) (spec : Syntax) (id : Ident) (m : Option StrLit)
    (label prog premise : Option Ident) (assumed : Array Term) (tys ev : Option Term)
    (facts : Array (TSyntax ``Parser.Tactic.simpLemma)) : CommandElabM Unit := do
  let alias ← match label with
    | some label =>
      elabCommand (← `(solcore_prepare $id $[[$m]]? as $label $[in $prog]? $[at $tys]? $[with $ev]?))
      pure label
    | none =>
      if m.isSome || prog.isSome || tys.isSome || ev.isSome then
        throwErrorAt spec "solcore_outcomes: `[\"m\"]`, `in`, `at` and `with` prepare a body; name it with `as`"
      pure id
  liftTermElabM do
    let premise? ← match premise with
      | some premise => some <$> realizeGlobalConstNoOverloadWithInfo premise
      | none => do
        let A := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom alias (alias.getId ++ `body))).getPrefix
        let contract ← match m with
          | some _ => some <$> realizeGlobalConstNoOverloadWithInfo id
          | none => contractOf? A
        let premises := apartPremises.getState (← getEnv)
        pure (contract.bind premises.find?)
    outcomes alias premise? assumed facts print

elab_rules : command
  | `(solcore_outcomes $id:ident $[[$m:str]]? $[as $label:ident]? $[in $prog:ident]?
      $[apart $premise:ident]? $[assuming [$assumed,*]]? $[at $tys:term]? $[with $ev:term]?
      $[using [$facts,*]]?) => do
    outcomesCommand false (← getRef) id m label prog premise (assumed.map (·.getElems) |>.getD #[])
      tys ev (facts.map (·.getElems) |>.getD #[])
  | `(solcore_outcomes? $id:ident $[[$m:str]]? $[as $label:ident]? $[in $prog:ident]?
      $[apart $premise:ident]? $[assuming [$assumed,*]]? $[at $tys:term]? $[with $ev:term]?
      $[using [$facts,*]]?) => do
    outcomesCommand true (← getRef) id m label prog premise (assumed.map (·.getElems) |>.getD #[])
      tys ev (facts.map (·.getElems) |>.getD #[])

end Solcore.Prove.Tactic
