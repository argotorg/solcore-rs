import Solcore.Prove.Tactic.Run
import Solcore.Prove.Load.Admission.Source

/-!
# Where a run stopped

A `solcore_run` or `solcore_step` that does not finish leaves the goal it reached. When a command
fails and a run left a goal of its own unsolved (one its goal became, which no later run of the
command takes up), the linter `linter.solcore.runReport` (on by default) adds an information
message at that run with what the report finds in that goal: where in the source the run stopped,
why, and what to write to go on. Each sentence says what the goal shows, or what the report looked
for and did not find. It reads the goal and changes nothing; a command that succeeds gets no
message.

The analysis reads the parts of the goal that still run the body (those that hold an
`EvalM.outcome`) as the evaluator would run them, through the matchers of `EvalM.outcome_bind` and
of the statement equations, entering a matcher only at its discriminants, to the first piece the
run did not reduce: a call no law gave (`applyFunction`, `invokeBody`, `applyValue`), a loop
(`evalLoop`), a condition the run did not decide (`decide P`, `if P then … else …`), or a
scrutinee that is not a constructor value. The frame around that piece names the body and its
source; the source's nodes, through `Load.admissionLocation`, give a source location.

The reports of one command are bounded: at most `maxReports` of them, all within one budget of
`solcore.runReport.maxHeartbeats` heartbeats, which the analysis polls at each subterm, node and law
it reads. Outside the budget are reading a body's source file to name a place
(`Load.admissionLocation` reads and hashes it) and printing the message, which Lean does when it
shows it, under its printer's own limits; the code a report proposes is printed within the budget.

`solcore_law_command` registers, for a body, the command toward its law; a report on a call to such
a body names the command. `solcore_outcomes` reads the term where its run stopped with the same
walk, and shares the reports on calls and loops.
-/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Command

register_option linter.solcore.runReport : Bool := {
  defValue := true
  descr := "after a command fails, report what the goal each `solcore_run` or `solcore_step` left \
    shows of where it stopped and why, and what to write to go on"
}

register_option solcore.runReport.maxHeartbeats : Nat := {
  defValue := 20000
  descr := "the heartbeats (in thousands, as `maxHeartbeats` counts them) that the run reports of \
    one command may use together"
}

/-! ## Commands toward a body's law -/

/-- For each loaded body `X` (with its definition `X.definition`), the command toward its law. -/
initialize lawCommands : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (body, command) => m.insert body command
    addImportedFn := fun modules => modules.foldl (fun m entries =>
      entries.foldl (fun m (body, command) => m.insert body command) m) {} }

/-- Whether `name` is the first token of a command. -/
private def startsCommand (env : Environment) (name : String) : Bool :=
  match Parser.getCategory (Parser.parserExtension.getState env).categories `command with
  | some cat => (Std.TreeMap.get? cat.tables.leadingTable (Name.mkSimple name)).isSome
  | none => false

/-- `solcore_law_command "c" for L "f", "g"` registers `c` as the command toward the laws of the
bodies `f` and `g` of the library loaded as `L`; a report on a call to one of them names `c`. It
refuses a `c` that starts no command, a body `L` does not load, and a body registered with another
command. -/
syntax (name := lawCommand) "solcore_law_command " str " for " ident str,+ : command

elab_rules : command
  | `(solcore_law_command $command:str for $library:ident $bodies:str,*) => do
    let name := command.getString
    unless startsCommand (← getEnv) name do
      throwErrorAt command "no command {name}"
    for body in bodies.getElems do
      let doc := body.getString
      let x := Load.leanName library.getId doc
      let unqualified (n : String) : String := match n.splitOn ":" with
        | _ :: rest@(_ :: _) => ":".intercalate rest
        | _ => n
      let mut loads := false
      for entry in Load.libraries.getState (← getEnv) do
        if entry.namespaceName == library.getId &&
            (entry.definitions ++ entry.methods).any (fun n => n == doc || unqualified n == doc) then
          loads := true
      unless loads && (← getEnv).contains (x ++ `definition) do
        throwErrorAt body "{library.getId} has no body {doc}"
      if let some other := (lawCommands.getState (← getEnv)).find? x then
        unless other == name do
          throwErrorAt body "{doc} of {library.getId} is registered with the command {other}"
      modifyEnv (lawCommands.addEntry · (x, name))

namespace Report
open Eval SourceSemantics Dynamic Frontend SourceInference

/-! ## What the goal waits on -/

/-- The construct a matcher of the evaluator belongs to, by the matcher's name. -/
inductive Construct where
  | ifThen | matchWith | loop | conditional | result | other
  deriving BEq, Inhabited

def Construct.ofMatcher (matcher : Name) : Construct :=
  let s := matcher.toString
  let has (part : String) := (s.splitOn part).length > 1
  if has "evalStatementForm_ifThen" then .ifThen
  else if has "evalStatementForm_match" || has "selectCase" || has "selectArms" ||
      has "matchCode" || has "matchValues" || has "matchHead" || has "skipPatterns" then .matchWith
  else if has "loopStep" || has "loopRound" then .loop
  else if has "conditional" then .conditional
  else if has "outcome_bind" || has "outcome_map" then .result
  else .other

/-- The first piece of a goal a run waits on. `path` holds the matchers around it, the outermost
first. -/
inductive Stop where
  | condition (prop : Expr) (path : Array Expr)
  | scrutinee (values : Array Expr) (path : Array Expr)
  | call (action outcome : Expr) (path : Array Expr)
  | loop (action : Expr) (path : Array Expr)
  | other (term : Expr) (path : Array Expr)
  deriving Inhabited

private def ctorParams? (e : Expr) : MetaM (Option Nat) := do
  let .const c _ := e.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? c | return none
  return some info.numParams

private def isLiteral (e : Expr) : Bool :=
  e.isLit || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).isLit)

private def manyConstructors (type : Expr) : MetaM Bool := do
  let .const n _ := (← whnfR type).getAppFn | return false
  let some (.inductInfo i) := (← getEnv).find? n | return false
  return i.ctors.length ≥ 2

/-- The parts of a stuck matcher's discriminant `d` that are not constructor values: `d` itself
when it is not one, else its arguments at types of several constructors that are not, at most
`limit` of them. -/
private def leaves (limit : Nat) : Nat → Expr → MetaM (Array Expr)
  | 0, _ => return #[]
  | fuel + 1, d => do
    Lean.Core.checkMaxHeartbeats "run report"
    let d := d.consumeMData
    if isLiteral d then return #[]
    let some params ← ctorParams? d | return #[d]
    let mut found := #[]
    for a in d.getAppArgs[params:] do
      if found.size ≥ limit then break
      if ← manyConstructors (← inferType a) then
        found := found ++ (← leaves limit fuel a)
    return found.extract 0 limit

private def classifyLeaves (path : Array Expr) (values : Array Expr) : MetaM Stop := do
  if let #[v] := values then
    if (← whnfR (← inferType v)).isConstOf ``Bool then
      return .condition (← mkEq v (mkConst ``Bool.true)) path
  return .scrutinee values path

/-- The state of one reading of a goal: the subterms read through and found to hold no piece the
run waits on (a goal shares its subterms, and each is read once), and how many times the reading
reached its depth limit. -/
structure Walk where
  seen : IO.Ref (Std.HashSet Expr)
  cuts : IO.Ref Nat

/-- The first piece of `e` the run waits on, in the order the evaluator runs it. A matcher is
entered at its discriminants only; its alternatives have not run. -/
def waiting (w : Walk) : Nat → Array Expr → Expr → MetaM (Option Stop)
  | 0, _, _ => do
    w.cuts.modify (· + 1)
    return none
  | fuel + 1, path, e => do
    let e := e.consumeMData
    if (← w.seen.get).contains e then return none
    Lean.Core.checkMaxHeartbeats "run report"
    if e.isAppOfArity ``EvalM.outcome 3 then
      let action := e.appFn!.appArg!
      if action.isAppOf ``evalLoop then return some (.loop action path)
      if action.isAppOf ``applyFunction || action.isAppOf ``invokeBody ||
          action.isAppOf ``applyValue then
        return some (.call action e path)
      if let some s ← waiting w fuel path action then return some s
      return some (.other e path)
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
      return some (.condition (e.getArg! 1) path)
    if e.isAppOfArity ``Decidable.decide 2 then
      return some (.condition (e.getArg! 0) path)
    if let some m ← matchMatcherApp? e then
      let path := path.push e
      for d in m.discrs do
        if let some s ← waiting w fuel path d then return some s
      for d in m.discrs do
        let found ← leaves 4 fuel d
        unless found.isEmpty do return some (← classifyLeaves path found)
      return some (.other e path)
    let cuts ← w.cuts.get
    for a in e.getAppArgs do
      if let some s ← waiting w fuel path a then return some s
    if (← w.cuts.get) == cuts then w.seen.modify (·.insert e)
    return none

/-- Whether `e` still runs a body: it holds an `EvalM.outcome`, or a statement about a run. -/
private def runsBody (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOfArity ``EvalM.outcome 3 || s.isAppOf ``CallOutcome ||
    s.isAppOf ``Returns || s.isAppOf ``Reverts).isSome

/-- A storage read past a write: `(Evm.sstore k v s).storage j` gives `(j, k)`. -/
private def storageRead? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  let some r := e.find? fun s =>
    s.isAppOfArity ``Evm.State.storage 2 && (s.getArg! 0).isAppOfArity ``Evm.sstore 3
    | return none
  return some (r.getArg! 1, (r.getArg! 0).getArg! 0)

/-! ## Where it is -/

/-- Each occurrence `e` names: the loaded body that owns it (`X` of its `X.id`) and its index. -/
def occurrences (e : Expr) : MetaM (Array (Name × Nat)) := do
  let found ← IO.mkRef (#[] : Array (Name × Nat))
  (← instantiateMVars e).forEach' fun s => do
    Lean.Core.checkMaxHeartbeats "run report"
    unless s.isAppOfArity ``OccurrenceId.mk 2 do return true
    if let .const owner _ := s.appFn!.appArg!.getAppFn then
      if let some n ← (evalNat s.appArg!).run then
        found.modify (·.push (owner.getPrefix, n))
    return false
  found.get

/-- The loaded body `X` that `e` names (`X.id`, `X.definition` or `X.source`, for which
`X.definition` exists): its head when it is one; else, while the head unfolds, the body the
unfolding names; else the first such constant inside it. -/
def namedBody? (e : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let named (c : Name) : Bool := match c with
    | .str x s => (s == "id" || s == "definition" || s == "source") &&
        env.contains (x ++ `definition) && env.contains (x ++ `id)
    | _ => false
  let inside (e : Expr) : Option Name :=
    (e.find? fun s => s.isConst && named s.constName!).map (·.constName!.getPrefix)
  let mut e := (← instantiateMVars e).consumeMData
  for _ in [0:8] do
    Lean.Core.checkMaxHeartbeats "run report"
    let .const c _ := e.getAppFn | return inside e
    if named c then return some c.getPrefix
    if (← ctorParams? e).isSome then return inside e
    let some e' ← unfoldDefinition? e | return inside e
    e := e'.consumeMData
  return inside e

/-- A loaded body: its library and the name its document gives it. -/
structure Located where
  entry : Load.Loaded
  name : String

/-- The library and the document name of the loaded body `X`. -/
def located? (x : Name) : MetaM (Option Located) := do
  for entry in Load.libraries.getState (← getEnv) do
    Lean.Core.checkMaxHeartbeats "run report"
    for name in entry.definitions ++ entry.methods do
      if Load.leanName entry.namespaceName name == x then return some ⟨entry, name⟩
  return none

/-- The last part of a document name: `f` of `std.f`. -/
private def shortName (name : String) : String :=
  (name.splitOn ".").getLast?.getD name

/-- A node of a body's source: whether it is a statement, its occurrence index and its form. -/
structure NodeView where
  statement : Bool
  index : Nat
  form : Expr

/-- The nodes of a source (a `TypedSource` term), in the order of its table. -/
def nodesOf (source : Expr) : MetaM (Array NodeView) := do
  let nodes ← Helpers.loadedElements (Helpers.field ``TypedSource.nodes source)
  nodes.filterMapM fun node => do
    Lean.Core.checkMaxHeartbeats "run report"
    unless node.isAppOfArity ``Node.statement 1 || node.isAppOfArity ``Node.expression 1 do
      return none
    let fields := node.appArg!.getAppArgs
    let some id := fields[0]? | return none
    let some form := fields[3]? | return none
    return some ⟨node.isAppOf ``Node.statement, ← Helpers.occurrenceIndex id, form⟩

/-- The source of the first frame in `e`: the body whose statements `e` runs. -/
def frameSource? (e : Expr) : Option Expr :=
  (e.find? (·.isAppOfArity ``Frame.mk 5)).map (·.getArg! 3)

/-- The node of `construct` one of whose branches holds an occurrence among `ids`, with its index
and the keyword that starts it. -/
def constructNode? (nodes : Array NodeView) (construct : Construct) (ids : Array Nat) :
    MetaM (Option (Nat × String)) := do
  for n in nodes do
    Lean.Core.checkMaxHeartbeats "run report"
    let f := n.form
    let (parts, token) : Array Expr × String := match construct with
      | .ifThen =>
        if f.isAppOfArity ``StatementForm.ifThen 3 then (#[f.getArg! 1, f.getArg! 2], "if")
        else (#[], "")
      | .matchWith =>
        if f.isAppOfArity ``StatementForm.matchWith 1 then (#[f.appArg!], "match") else (#[], "")
      | .loop =>
        if f.isAppOfArity ``StatementForm.forLoop 4 then (#[f.getArg! 1, f.getArg! 3], "for")
        else if f.isAppOfArity ``StatementForm.whileLoop 2 then
          (#[f.getArg! 0, f.getArg! 1], "while")
        else (#[], "")
      | .conditional =>
        if f.isAppOfArity ``ExpressionForm.conditional 3 then (#[f.getArg! 1, f.getArg! 2], "")
        else (#[], "")
      | _ => (#[], "")
    for part in parts do
      if (← occurrences part).any (ids.contains ·.2) then return some (n.index, token)
  return none

/-- The calls among `nodes` whose callee is a reference written with the name `short`. -/
def callSites (nodes : Array NodeView) (short : String) : MetaM (Array Nat) := do
  let mut sites := #[]
  for n in nodes do
    Lean.Core.checkMaxHeartbeats "run report"
    unless n.form.isAppOfArity ``ExpressionForm.call 3 do continue
    let callee ← Helpers.occurrenceIndex (n.form.getArg! 0)
    let some c := nodes.find? (·.index == callee) | continue
    unless c.form.isAppOfArity ``ExpressionForm.reference 2 do continue
    if let .lit (.strVal name) := c.form.getArg! 0 then
      if shortName name == short then sites := sites.push n.index
  return sites

/-- The position of the loop at `index` among the body's loops, as `solcore_loop` counts them. -/
def loopNumber (nodes : Array NodeView) (index : Nat) : Nat :=
  (nodes.filter fun n => n.statement && n.index < index &&
    (n.form.isAppOfArity ``StatementForm.forLoop 4 ||
      n.form.isAppOfArity ``StatementForm.whileLoop 2)).size

/-- The source place of a node of `x`: ` (file:line:column, source statement n of item)`, or less
when the source is not found; empty when `x` has no positions. -/
def place (x : Name) (index : Nat) (token : String) : MetaM String := do
  let some b ← located? x | return ""
  Load.admissionLocation b.entry b.name index token none

/-! ## The text -/

/-- What a report says of the run: its tactic, the alias as written, and its facts. -/
structure RunText where
  tactic : String
  alias : String
  config : String
  facts : Array String
  factNames : Array Name
  program : Option String

def RunText.ofSyntax (stx : Syntax) : RunText :=
  let text (s : Syntax) := (s.unsetTrailing.reprint.getD "").trimAscii.copy
  let step := stx.getKind == ``solcoreStep
  let list := if step then stx[4]! else stx[3]!
  let args := if list.getNumArgs == 0 then #[] else list[1]!.getSepArgs
  let facts := args.map text
  let factNames := args.map fun arg => (Parser.Term.dropParens arg[2]!).getId
  if step then
    { tactic := "solcore_step", alias := text stx[1]!, config := "", facts, factNames,
      program := some (text stx[3]!) }
  else
    { tactic := "solcore_run", alias := text stx[2]!, config := text stx[1]!,
      facts, factNames, program := none }

/-- The run with the fact `c` added. -/
def RunText.withFact (r : RunText) (c : String) : String :=
  let facts := ", ".intercalate (r.facts.push c).toList
  let config := if r.config.isEmpty then "" else r.config ++ " "
  match r.program with
  | some p => s!"{r.tactic} {r.alias} in {p} [{facts}]"
  | none => s!"{r.tactic} {config}{r.alias} [{facts}]"

/-- Where the run stopped, as the report found it: at a node; at a call, beside the one call the
body writes with the callee's name; beside the earliest part of the body the goal names; or not
found. -/
inductive Where where
  | exact (place : String)
  | site (callee place : String)
  | guess (place : String)
  | unknown

def Where.text (what : String) : Where → String
  | .exact place => s!"at {what}{place}."
  | .site callee place => s!"at {what}; the body writes one call to `{callee}`{place}."
  | .guess place => s!"at {what}; the report did not find its place, and the earliest part of \
      the body the goal names is{place}."
  | .unknown => s!"at {what}; the report did not find where in the body it is."

/-- `make place`, or `unknown` when `place` is empty. -/
private def placed (make : String → Where) (place : String) : Where :=
  if place.isEmpty then .unknown else make place

/-- Reduce projections of constructors in a need, leaving the rest as the law states it.
In particular, a callee's heap can have many cells, all discarded by `Heap.evm`. -/
private def reduceProjections (e : Expr) : MetaM Expr :=
  Meta.transform e (skipConstInApp := true) (post := fun t => do
    if let .proj _ i s := t then
      return .done ((← projectCore? s.consumeMData i).getD t)
    let .const f _ := t.getAppFn | return .done t
    let some info ← getProjectionFnInfo? f | return .done t
    let args := t.getAppArgs
    let some s := args[info.numParams]? | return .done t
    let some field ← projectCore? s.consumeMData info.i | return .done t
    return .done (mkAppN field (args.extract (info.numParams + 1))))

/-- What a closed `Nat` term evaluates to. -/
private inductive ClosedNat where
  | small (n : Nat)
  | large
  | unknown

/-- Evaluate the closed `Nat` term `e` within `budget` heartbeats. The caller's state is kept:
an evaluation can log (an exponent past its threshold does). -/
private def closedNat (e : Expr) (budget : Nat := 200000) : MetaM ClosedNat :=
  mapCoreM (fun x => withReader (fun c : Lean.Core.Context =>
    { c with maxHeartbeats := budget }) x) do
  withCurrHeartbeats do
  tryCatchRuntimeEx
    (do
      let some n := (← withoutModifyingState (whnfD e)).rawNatLit? | return .unknown
      return if n < 65536 then .small n else .large)
    fun ex => do
      if ex.isInterrupt then throw ex
      return .unknown

/-- A term as the report on a call shows it, equal to `e` up to unfolding: projections of
constructors reduced; a `Nat` numeral as its literal, so that a byte the loader wrote (a numeral
of a `Nat` numeral) prints as `122` and not as `OfNat.ofNat 122`; and a closed `Nat` term that
evaluates to a number below 65536 as that number (`0 + 32 * (1 + slots bs)` at a literal `bs`
reads `64`). At most 16 evaluations are tried, each within its own small budget. -/
private def displayForm (e : Expr) : MetaM Expr := do
  let e ← reduceProjections e
  let e := e.replace fun t =>
    if t.isAppOfArity ``OfNat.ofNat 3 && (t.getArg! 0).isConstOf ``Nat && (t.getArg! 1).isRawNatLit
    then some (t.getArg! 1) else none
  let tries ← IO.mkRef 0
  Meta.transform e (pre := fun t => do
    if !t.isApp || t.hasFVar || t.hasMVar || t.hasLooseBVars then return .continue
    let isNat ← try pure ((← inferType t).isConstOf ``Nat) catch _ => pure false
    unless isNat do return .continue
    if (← tries.get) ≥ 16 then return .continue
    tries.modify (· + 1)
    match ← closedNat t with
    | .small n => return .done (mkRawNatLit n)
    | .large => return .done t
    | .unknown => return .continue)

/-- The hypotheses and program extensions the run can use for a law's premise. -/
private def premiseProof? (t : Expr) : MetaM (Option Expr) := do
  let_expr Program.Extends base p := t | return (← findLocalDeclWithType? t).map mkFVar
  observing? (extensionProof base p)

/-- What a matching law still needs, in binder order. -/
structure LawNeeds where
  name : Name
  needs : Array MessageData
  missingInstance : Bool

/-- The laws tagged `@[solcore_law]` (erased ones left out) whose left side unifies with `outcome`
at reducible transparency, as the run's `simp` matches them, at most eight. Try the instances
in order before printing any needs, since each can determine arguments of the next. -/
def lawPremises (outcome : Expr) : MetaM (Array LawNeeds) := do
  let some ext ← getSimpExtension? `solcore_law | return #[]
  let theorems ← ext.getTheorems
  let matched ← theorems.post.getMatch outcome
  let mut laws := #[]
  for thm in matched do
    Lean.Core.checkMaxHeartbeats "run report"
    if laws.size ≥ 8 then break
    if theorems.erased.contains thm.origin then continue
    let .decl name .. := thm.origin | continue
    let law? ← withNewMCtxDepth do
      let (args, binders, conclusion) ← forallMetaTelescopeReducing (← inferType (← thm.getValue))
      let some (_, lhs, _) := (← whnfR conclusion).eq? | return none
      unless ← withReducible (isDefEq lhs outcome) do return none
      for a in args, bi in binders do
        if ← a.mvarId!.isAssigned then continue
        let t ← instantiateMVars (← inferType a)
        if bi.isInstImplicit then
          let .some inst ← trySynthInstance t | continue
          discard <| withReducibleAndInstances (isDefEq a inst)
        else if ← isProp t then
          if let some proof ← premiseProof? t then a.mvarId!.assign proof
      -- An undetermined argument can already be visible in a later need.
      let mut shown : Array Expr := #[]
      let mut needs := #[]
      let mut missingInstance := false
      for (a, bi) in (args.zip binders).reverse do
        if ← a.mvarId!.isAssigned then continue
        let t ← displayForm (← instantiateMVars (← inferType a))
        if bi.isInstImplicit then
          missingInstance := true
          needs := needs.push m!"an instance of {(← ppExpr t).nest 4}"
        else if ← isProp t then
          needs := needs.push (MessageData.ofFormat ((← ppExpr t).nest 4))
        else
          if shown.any (a.occurs ·) then continue
          needs := needs.push m!"an argument the call does not determine, of type {← ppExpr t}"
        shown := shown.push t
      return some (LawNeeds.mk name needs.reverse missingInstance)
    if let some law := law? then laws := laws.push law
  return laws

private def lines (es : Array Expr) : MessageData :=
  MessageData.joinSep (es.toList.map fun e => m!"  {e}") "\n"

/-- The parts of a goal: each conjunct, below every `∃` (its variable a local). -/
private def openParts {α : Type} : Nat → Array Expr → List Expr → (Array Expr → MetaM α) →
    MetaM α
  | 0, acc, todo, k => k (acc ++ todo.toArray)
  | _ + 1, acc, [], k => k acc
  | fuel + 1, acc, t :: rest, k => do
    let t := (← instantiateMVars t).consumeMData
    if t.isAppOfArity ``And 2 then
      return ← openParts fuel acc (t.appFn!.appArg! :: t.appArg! :: rest) k
    if t.isAppOfArity ``Exists 2 then
      if let .lam n ty body bi := t.appArg!.consumeMData then
        return ← withLocalDecl n bi ty fun x => openParts fuel acc (body.instantiate1 x :: rest) k
    openParts fuel (acc.push t) rest k

/-- The innermost matcher of `path` that belongs to a construct, with the construct. -/
private def site (path : Array Expr) : Construct × Option Expr :=
  path.foldl (init := (.other, none)) fun acc m =>
    match (m.getAppFn.constName?.map Construct.ofMatcher).getD .other with
    | .other => acc
    | c => (c, some m)

/-- The run's own body `X`, through its alias `A`: `A.source` names `X.source`. -/
private def aliasBody? (alias : String) : MetaM (Option Name) := do
  try
    let body ← resolveGlobalConstNoOverload (mkIdent (alias.toName ++ `body))
    namedBody? (mkConst (body.getPrefix ++ `source))
  catch _ => return none

/-- The value a call runs when the callee is not a body the run knows: `applyValue`'s callee, or
the first argument of the prelude's `invoke`, the value it calls. -/
private def callbackValue? (action : Expr) : MetaM (Option Expr) := do
  if action.isAppOf ``applyValue then return some (action.getArg! 1)
  let some x ← namedBody? (action.getArg! 1) | return none
  unless (`Sol.Prelude).isPrefixOf x do return none
  unless x matches .str _ "invoke" do return none
  let arguments := (← instantiateMVars (action.getArg! 3)).consumeMData
  unless arguments.isAppOfArity ``List.cons 3 do return none
  let callee := (arguments.getArg! 1).consumeMData
  if callee.isAppOfArity ``Value.global 1 || callee.isAppOfArity ``Value.closure 1 then
    return some callee.appArg!
  return some callee

/-- Lines on a storage read past a write at another slot, if `e` holds one. -/
private def readNote (e : Expr) : MetaM (Option MessageData) := do
  let some (j, k) ← storageRead? e | return none
  if j == k then return none
  let between (t : Expr) : Bool := Id.run do
    let mut t := t.consumeMData
    if t.isAppOfArity ``Not 1 then t := t.appArg!.consumeMData
    unless t.isAppOfArity ``Ne 3 || t.isAppOfArity ``Eq 3 do return false
    let a := t.getArg! 1
    let b := t.getArg! 2
    return (a == j && b == k) || (a == k && b == j)
  let told ← (← getLCtx).findDeclM? fun d => do
    if d.isImplementationDetail then return none
    return if between (← instantiateMVars d.type) then some d.userName else none
  let read := m!"\nIt reads slot{indentExpr j}\npast a write at slot{indentExpr k}"
  if let some h := told then
    return some m!"{read}\nand the read stays in the goal, though the hypothesis `{h}` says how \
      the two meet: the rules the run used do not read past the write with it."
  return some m!"{read}\nand the report found no hypothesis that says whether the two differ. To \
    go on, pass one of these as a fact, the first in this direction:\
    {indentExpr (← mkAppM ``Ne #[j, k])}{indentExpr (← mkEq j k)}"

/-- `e` as code to write: printed within the analysis, or `none` when the printer leaves a part
out (`⋯`) or prints a name no one can write (`✝`). -/
private def asCode? (e : Expr) : MetaM (Option String) := do
  let f ← withOptions (fun o => o.set `pp.maxSteps (5000 : Nat)) (ppExpr e)
  let s := f.pretty 100000
  if (s.splitOn "⋯").length > 1 || (s.splitOn "✝").length > 1 then return none
  return some s

/-- A name for a case split that the context and the run's facts do not use. -/
private def freshName (lctx : LocalContext) (facts : Array String) : String := Id.run do
  let words := facts.foldl (init := #[]) fun acc f =>
    acc ++ (f.split fun ch => !(ch.isAlphanum || ch == '_' || ch == '\'' || ch == '.')).toArray.map (·.copy)
  for i in [0:32] do
    let c := if i == 0 then "c" else s!"c{i}"
    unless (lctx.findFromUserName? c.toName).isSome || words.contains c do return c
  return "c_case"

/-- What to write when a hypothesis of the goal states the condition or its negation, up to
reducible unfolding: to pass it, or, for one the run has among its facts, to state it in the
form shown. -/
private def conditionFact? (r : RunText) (before : Std.HashSet FVarId) (prop : Expr) :
    MetaM (Option MessageData) := withNewMCtxDepth do
  let prop := (← instantiateMVars prop).consumeMData
  let neg := mkNot prop
  let lctx ← getLCtx
  let mut found : Option MessageData := none
  for d in lctx do
    Lean.Core.checkMaxHeartbeats "run report"
    if d.isImplementationDetail || !before.contains d.fvarId || d.userName.hasMacroScopes then continue
    let type := (← instantiateMVars d.type).consumeMData
    unless type == prop || type == neg do
      unless ← withReducible (isDefEq type prop <||> isDefEq type neg) do continue
    let name := d.userName
    unless (lctx.findFromUserName? name).map (·.fvarId) == some d.fvarId do continue
    unless r.factNames.contains name do
      found := some m!"To go on, pass the hypothesis `{name}` as a fact."
      continue
    return some m!"The run has `{name}` among its facts but does not decide this condition. \
      To go on, state `{name}` in the form shown."
  return found

/-- What to write for a condition no hypothesis states. -/
private def caseSplit (r : RunText) (before : Std.HashSet FVarId) (prop : Expr) :
    MetaM MessageData := do
  let pass := "To go on, pass it or its negation as a fact"
  if prop.hasAnyFVar (!before.contains ·) then
    return m!"{pass}; it names a variable the run introduced, so the report writes no line for it."
  let some code ← asCode? prop
    | return m!"{pass}; it does not print as code in full, so the report writes no line for it."
  let c := freshName (← getLCtx) r.facts
  return m!"{pass}, in this form; for both cases:\n  by_cases {c} : {code} <;> {r.withFact c}"

/-- A function like `lidx` returns a method call and takes one dictionary entry. Look up the
command for that implementation's method, since other implementations can have other laws. -/
private def forwardedCommand? (x : Name) (action : Expr) : MetaM (Option String) := do
  unless action.isAppOf ``applyFunction do return none
  let some entries ← getListLit? (action.getArg! 2).consumeMData | return none
  let #[entry] := entries | return none
  let_expr Prod.mk _ _ _ evidence := entry | return none
  let_expr TraitEvidence.implementation goal implementation _ := evidence | return none
  let_expr ProgramImplId.declaration id := implementation | return none
  let some impl := id.constName? | return none
  let_expr TraitResolution.Predicate.mk _ _ trait _ _ := goal | return none
  let_expr ProgramTraitId.declaration traitId := trait | return none
  let nodes ← nodesOf (mkConst (x ++ `source))
  let #[stmt] := nodes.filter (·.statement) | return none
  let_expr StatementForm.returnStmt value := stmt.form | return none
  let_expr Option.some _ call := value | return none
  let index ← Helpers.occurrenceIndex call
  let some node := nodes.find? (·.index == index) | return none
  let_expr ExpressionForm.methodCall tr name _ _ := node.form | return none
  unless tr == traitId do return none
  let some method := getStringValue? name | return none
  return (lawCommands.getState (← getEnv)).find? (impl.getPrefix.str method)

/-- The call alone, the laws that match its outcome and what to supply to the run. -/
private def callText (action outcome : Expr) (x? : Option Name) (forOutcomes : Bool) :
    MetaM MessageData := do
  let direct := x?.bind ((lawCommands.getState (← getEnv)).find? ·)
  let forwarded ← match x? with
    | some x => if forOutcomes && direct.isNone then forwardedCommand? x action else pure none
    | none => pure none
  let command := direct <|> forwarded
  let hint := match command with
    | some c =>
      let whose := if forwarded.isSome then "the called method's" else "this body's"
      m!"\n`solcore_law_command` registers `{c}` as the command toward {whose} law; \
        std/proofs/README.md says what std's commands prove and what each needs first."
    | none => .nil
  let call := m!"The run applied no law to this call:{indentExpr (← displayForm action)}"
  let laws ← lawPremises outcome
  if laws.isEmpty then
    let advice := if forOutcomes then
        let other := if command.isSome then ", or run the registered command before it" else ""
        m!"prove a law tagged `@[solcore_law]` before `solcore_outcomes`{other}."
      else
        let prepare := match x? with
          | some x => m!" Its body is `{x}.definition`: `solcore_prepare {x}.definition as F` \
              prepares it, with `at [...]` and `with evidenceDictionary [...]` when it takes type \
              arguments or evidence (`Tactic/Prepare/Command.lean`), and `solcore_run F` proves a \
              `CallOutcome` law of it when the calls it makes have laws."
          | none => .nil
        m!"give the call a law, as a fact or tagged `@[solcore_law]`.{prepare}"
    return m!"{call}\nThe report found no law tagged `@[solcore_law]` whose left side matches \
      it. To go on, {advice}{hint}"
  let listed := MessageData.joinSep (laws.toList.map fun ⟨n, needs, _⟩ =>
    if needs.isEmpty then
      m!"  {n}: the report found nothing of it left to show, and the run did not apply it"
    else m!"  {n}:\n{MessageData.joinSep (needs.toList.map fun p => m!"    {p}") "\n"}") "\n"
  let advice := if forOutcomes then
      "pass what the law needs. A proved fact goes in `using [...]`. A premise on the state the \
        body starts in, which this report writes `h.evm`, goes in `assuming [fun s => ...]`, and \
        so does an instance."
    else
      let instanceNote := if laws.any (·.missingInstance) then
          " An instance comes from a hypothesis of the theorem, written in `[...]`."
        else ""
      "pass what the case you prove needs as facts, in this form." ++ instanceNote
  return m!"{call}\nThese laws tagged `@[solcore_law]` have a left side that matches it, and the \
    run applies one only when it shows what the law needs. Under each, what the report did not \
    find among the hypotheses:\n{listed}\nTo go on, {advice}{hint}"

/-- Whether `e` runs an assembly block: `(evalStatementForm frame (.assembly _ _)).outcome h`. -/
private def runsAssembly (e : Expr) : Bool :=
  e.isAppOfArity ``EvalM.outcome 3 &&
    e.appFn!.appArg!.isAppOfArity ``evalStatementForm 2 &&
    e.appFn!.appArg!.appArg!.isAppOf ``StatementForm.assembly

/-- What to write for an assembly block in the body prepared as `alias`. -/
private def assemblyText (alias : String) : MessageData :=
  m!"A run does not go through an assembly block. To go on, state the law of the function that \
    holds the block and prove it with `solcore_opcode`, which runs its assembly blocks with `n` \
    steps of Yul fuel and takes facts as a run does (docs/proving.md, section 12):\n  \
    solcore_opcode {alias} fuel n [facts]"

/-- The loop's source node, when found, and the report with its `solcore_loop` line. -/
private def loopText (alias : String) (action : Expr) :
    MetaM (Option (Name × Nat × String) × MessageData) := do
  let text := "A run does not go through a loop. To go on, prove the loop's law and rewrite by \
    it (docs/proving.md, section 10)"
  let unknown : Option (Name × Nat × String) × MessageData := (none, m!"{text}.")
  let some source := frameSource? (action.getArg! 0) | return unknown
  let some x ← namedBody? source | return unknown
  let some condition := (((← occurrences (action.getArg! 1)).filter (·.1 == x)).map (·.2))[0]?
    | return unknown
  let nodes ← nodesOf source
  let some (index, token) ← constructNode? nodes .loop #[condition] | return unknown
  let n := loopNumber nodes index
  let number := if n == 0 then "" else s!"{n} "
  let line := if (← aliasBody? alias) == some x then
      m!"  solcore_loop {alias} {number}as L"
    else
      m!"  solcore_loop F {number}as L  -- F: `{x}` prepared by `solcore_prepare`"
  return (some (x, index, token), m!"{text}:\n{line}")

/-- The report on the parts of a goal that the run `r` left. `before` holds the variables of the
goal the run began with; `statedFalse` says whether that goal held `False`. -/
private def reportParts (r : RunText) (before : Std.HashSet FVarId) (statedFalse : Bool)
    (parts : Array Expr) : MetaM MessageData := do
  let header (w : String) : MessageData := m!"{r.tactic} {r.alias} stopped {w}"
  if !statedFalse && parts.any (·.consumeMData.isConstOf ``False) then
    return m!"{r.tactic} {r.alias} left a goal that holds `False`: with the facts in scope, the \
      statement does not hold (the body runs to another value, a revert or a form the evaluator \
      does not cover, or a part of the statement is false). Compare the statement with the body."
  let walk : Walk := ⟨← IO.mkRef {}, ← IO.mkRef 0⟩
  let running := parts.filter runsBody
  let mut found? : Option (Stop × Expr) := none
  for part in running do
    if let some s ← waiting walk 256 #[] part then
      found? := some (s, part)
      break
  let some (stop, root) := found? | do
    let shown := (parts.toList.take 3).toArray
    let more := if parts.size > 3 then m!"\n(the first 3 of its {parts.size} parts)" else .nil
    let mut note := MessageData.nil
    for part in shown do
      if let some n ← readNote part then note := note ++ n
    if running.isEmpty then
      return m!"{r.tactic} {r.alias} ran to the end: the goal shows no part of the body still to \
        run. What is left of the statement:\n{lines shown}{more}{note}\nTo go on, pass the \
        definitions your statement uses and the facts that close what is left, or correct the \
        statement."
    let depth := if (← walk.cuts.get) > 0 then ", within the depth it reads," else ""
    return m!"{r.tactic} {r.alias} stopped; the goal still runs a part of the body, and the \
      report found nothing there{depth} that the run waits on. Read the unsolved goal for the \
      part the run did not reduce.{note}"
  let path := match stop with
    | .condition _ path | .scrutinee _ path | .call _ _ path | .loop _ path | .other _ path => path
  -- The body around the stop: the frame of the innermost matcher around it whose alternatives
  -- hold one, the rest of that body.
  let source? := path.toList.reverse.findSome? frameSource?
  let guessWhere : MetaM Where := do
    let owner? ← match source? with
      | some s => namedBody? s
      | none => pure none
    -- The innermost matcher around the stop that names a part of the body.
    for scope in path.toList.reverse do
      let found ← occurrences scope
      let some x := owner? <|> found[0]?.map (·.1) | continue
      let some first := ((found.filter (·.1 == x)).map (·.2)).toList.min? | continue
      return placed .guess (← place x first "")
    return .unknown
  let exactOr (construct : Construct) (site? : Option Expr) : MetaM Where := do
    if let some s := site? then
      if let some source := frameSource? s <|> source? then
        if let some x ← namedBody? source then
          let ids := ((← occurrences s).filter (·.1 == x)).map (·.2)
          if let some (index, token) ← constructNode? (← nodesOf source) construct ids then
            let p ← place x index token
            unless p.isEmpty do return .exact p
    guessWhere
  match stop with
  | .condition prop path =>
    let (construct, site?) := site path
    let w ← exactOr construct site?
    let decided := "The run did not decide"
    let (what, why) := match construct with
      | .ifThen => ("the `if`", s!"{decided} its condition with the facts it had:")
      | .matchWith => ("the `match`", s!"{decided} which case it takes, which depends on:")
      | .loop => ("the loop", s!"{decided} the condition of this round with the facts it had:")
      | .conditional =>
        ("the conditional expression", s!"{decided} its condition with the facts it had:")
      | _ => ("a condition", s!"{decided} this condition with the facts it had:")
    if let some fact ← conditionFact? r before prop then
      return m!"{header (w.text what)}\n{why}{indentExpr prop}\n{fact}"
    if let some note ← readNote prop then
      return m!"{header (w.text what)}{note}\nThe condition that waits on the read:\
        {indentExpr prop}"
    return m!"{header (w.text what)}\n{why}{indentExpr prop}\n{← caseSplit r before prop}"
  | .scrutinee values path =>
    let (construct, site?) := site path
    let w ← exactOr construct site?
    let what := if construct == .matchWith then "the `match`" else "a `match`"
    let mut notes := MessageData.nil
    for v in values do
      if let some n ← readNote v then notes := notes ++ n
    let (which, state) := if values.size == 1 then
        ("this part of what it matches on is", "state it")
      else ("these parts of what it matches on are", "state the one its cases test")
    return m!"{header (w.text what)}\nIt does not reduce: {which} not in constructor form:\n\
      {lines values}{notes}\nTo go on, {state} in constructor form in the statement, or split it \
      before the run (`cases` on it)."
  | .call action outcome _ =>
    if let some v ← callbackValue? action then
      return m!"{header ((← guessWhere).text "a call of a value")}\nThe callee is the value\
        {indentExpr v}\nand the run applied no law to this call. To go on, state its run as a \
        premise, a `CallOutcome` of{indentExpr action}\npass a premise that gives it with what \
        that premise needs, or use `solcore_obtain_call` (docs/proving.md, section 12, says what \
        it needs)."
    let x? ← namedBody? (action.getArg! 1)
    let b? ← match x? with
      | some x => located? x
      | none => pure none
    let short := b?.map (shortName ·.name)
    let w ← match short, source? with
      | some s, some source => do
        match ← namedBody? source with
        | some owner =>
          let sites ← callSites (← nodesOf source) s
          if h : sites.size = 1 then pure (placed (.site s) (← place owner sites[0] s))
          else guessWhere
        | none => guessWhere
      | _, _ => guessWhere
    let what := match short with
      | some s => s!"a call to `{s}`"
      | none => "a call"
    return m!"{header (w.text what)}\n{← callText action outcome x? false}"
  | .loop action _ =>
    let (site?, text) ← loopText r.alias action
    let w ← match site? with
      | some (x, index, token) => pure (placed .exact (← place x index token))
      | none => guessWhere
    return m!"{header (w.text "the loop")}\n{text}"
  | .other term _ =>
    if runsAssembly term then
      return m!"{header ((← guessWhere).text "an assembly block")}\n{assemblyText r.alias}"
    let note := (← readNote term).getD .nil
    return m!"{header ((← guessWhere).text "a term it does not reduce")}\nThe term is\
      {indentExpr term}{note}"

/-- The line a report gives in place of its analysis past the budget. -/
private def limitLine (r : RunText) : MessageData :=
  m!"{r.tactic} {r.alias} stopped; the reports of this command read goals within a fixed amount \
    of work (`solcore.runReport.maxHeartbeats`), and this one needs more, so it says nothing \
    about where or why."

private def withReportBudget {α : Type} (budget : Nat) (limit : α) (read : MetaM α) : MetaM α :=
  mapCoreM (fun x => withReader (fun c : Lean.Core.Context =>
    { c with maxHeartbeats := max budget 1 }) x) do
  withCurrHeartbeats do
  tryCatchRuntimeEx read fun ex => do
    unless ex.isMaxHeartbeat do throw ex
    return limit

/-- The report on the goal `g` that the run `r` left, within `budget` heartbeats; past them, the
limit line. -/
def reportGoal (r : RunText) (before : Std.HashSet FVarId) (statedFalse : Bool) (g : MVarId)
    (budget : Nat) : MetaM MessageData :=
  withReportBudget budget (limitLine r) <| g.withContext do
    openParts 64 #[] [← g.getType] fun parts => do
      addMessageContext (← reportParts r before statedFalse parts)

/-- The piece `solcore_outcomes` waits on in `e`, or why the command must show `e` in full. -/
def reportOutcome (alias : String) (e : Expr) : MetaM (Except String MessageData) := do
  let budget := solcore.runReport.maxHeartbeats.get (← getOptions) * 1000
  let limit : Except String MessageData :=
    .error "The report reached its heartbeat limit (`solcore.runReport.maxHeartbeats`)."
  if budget == 0 then return limit
  try
    withReportBudget budget limit do
      let walk : Walk := ⟨← IO.mkRef {}, ← IO.mkRef 0⟩
      let some stop ← waiting walk 256 #[] e |
        return .error "The report found no piece the run waits on."
      match stop with
      | .call action outcome _ =>
        let x? ← namedBody? (action.getArg! 1)
        return .ok (← callText action outcome x? true)
      | .loop action _ => return .ok (← loopText alias action).2
      | .condition prop _ =>
        return .ok m!"The run did not decide this condition with the facts it had:\
          {indentExpr prop}\nTo go on, pass a fact that decides it with `using [...]`."
      | .scrutinee values _ =>
        let which := if values.size == 1 then "this part of what it matches on is"
          else "these parts of what it matches on are"
        return .ok m!"The run does not reduce a `match`: {which} not in constructor form:\n\
          {lines values}\nTo go on, pass a fact that puts it in constructor form with \
          `using [...]`."
      | .other term _ =>
        if runsAssembly term then return .ok (assemblyText alias)
        return .ok m!"The run does not reduce this term:{indentExpr term}"
  catch _ => return .error "The report could not read the term."

/-! ## The linter -/

/-- At most this many reports for one command. -/
def maxReports : Nat := 4

/-- A run's tactic node, the context it ran in, and the outermost tactic node around it. -/
private structure RunNode where
  ctx : ContextInfo
  info : TacticInfo
  outer : TacticInfo

private def isRun (stx : Syntax) : Bool :=
  stx.getKind == ``solcoreRun || stx.getKind == ``solcoreStep

private def collect : Nat → Option ContextInfo → Option TacticInfo → Array RunNode → InfoTree →
    Array RunNode
  | 0, _, _, acc, _ => acc
  | fuel + 1, ctx?, outer?, acc, .context ctx t =>
    collect fuel (ctx.mergeIntoOuter? ctx?) outer? acc t
  | fuel + 1, ctx?, outer?, acc, .node i ts =>
    let outer? := outer? <|> match i with
      | .ofTacticInfo ti => some ti
      | _ => none
    let acc := match ctx?, i, outer? with
      | some ci, .ofTacticInfo ti, some o => if isRun ti.stx then acc.push ⟨ci, ti, o⟩ else acc
      | _, _, _ => acc
    ts.foldl (collect fuel (i.updateContext? ctx?) outer?) acc
  | _ + 1, _, _, acc, .hole _ => acc

/-- Whether the goal `g` is still open in `mctx`: not assigned, or assigned a term with an open
goal or with the placeholder that error recovery leaves. -/
private def unsolved (mctx : MetavarContext) (g : MVarId) : Bool :=
  (mctx.findDecl? g).isSome &&
    let v := (instantiateMVarsCore mctx (.mvar g)).1
    v.hasExprMVar || v.hasSyntheticSorry

/-- Whether the goal `g` became `g'`, or holds it, in `mctx`, through the goals that `intro` and
its like leave pending (delayed assignments). -/
private def leadsTo (mctx : MetavarContext) (g g' : MVarId) : Bool :=
  go 16 g
where
  go : Nat → MVarId → Bool
    | 0, _ => false
    | fuel + 1, g =>
      g == g' || ((instantiateMVarsCore mctx (.mvar g)).1.findMVar? fun m =>
        m == g' || match mctx.getDelayedMVarAssignmentCore? m with
          | some d => go fuel d.mvarIdPending
          | none => false).isSome

/-- Whether an error of `messages` lies within `stx`: the run threw, and its error says why. -/
private def threw (fileMap : FileMap) (messages : MessageLog) (stx : Syntax) : Bool :=
  match stx.getPos?, stx.getTailPos? with
  | some first, some last =>
    let first := fileMap.toPosition first
    let last := fileMap.toPosition last
    let le (a b : Position) := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
    messages.reportedPlusUnreported.toList.any fun m =>
      m.severity matches .error && le first m.pos && le m.pos last
  | _, _ => false

/-- After a command that failed, report each run that left a goal of its own open, one its goal
became, which no later run took up. -/
def runReportLinter : Linter where
  run := withSetOptionIn fun stx => do
    unless Linter.getLinterValue linter.solcore.runReport (← Linter.getLinterOptions) do return
    unless (← get).messages.hasErrors do return
    unless (stx.find? isRun).isSome do return
    let runs := (← getInfoTrees).foldl (collect 100000 none none) #[]
    -- A run's syntax can carry two tactic nodes with the same goals; keep the first.
    let runs := runs.foldl (init := #[]) fun acc r =>
      if acc.any (fun q => q.info.stx.getPos? == r.info.stx.getPos? &&
          q.info.goalsBefore == r.info.goalsBefore) then acc else acc.push r
    let open_ := runs.filterMap fun r => do
      let g0 ← r.info.goalsBefore.head?
      let goals := r.info.goalsAfter.filter fun g =>
        leadsTo r.info.mctxAfter g0 g && unsolved r.outer.mctxAfter g
      if goals.isEmpty then none else some (r, g0, goals)
    let mut pending := #[]
    for h : i in [0:open_.size] do
      let (r, g0, goals) := open_[i]
      let continued := (open_.extract (i + 1) open_.size).any fun (r', _, _) =>
        match r'.info.goalsBefore.head? with
        | some g' => goals.any (leadsTo r'.info.mctxBefore · g')
        | none => false
      if continued || threw (← getFileMap) (← get).messages r.info.stx then continue
      pending := pending.push (r, g0, goals)
    let budget := solcore.runReport.maxHeartbeats.get (← getOptions) * 1000
    let mut used := 0
    for h : i in [0:pending.size] do
      if i == maxReports then break
      let (r, g0, goals) := pending[i]
      let some g := goals.head? | continue
      let some decl := r.info.mctxAfter.findDecl? g | continue
      let text := RunText.ofSyntax r.info.stx
      let start? := r.info.mctxBefore.findDecl? g0
      let before : Std.HashSet FVarId := match start? with
        | some d => d.lctx.foldl (fun s d => s.insert d.fvarId) {}
        | none => {}
      let statedFalse := match start? with
        | some d => ((instantiateMVarsCore r.info.mctxBefore d.type).1.find?
            (·.isConstOf ``False)).isSome
        | none => false
      let ctx := { r.ctx with mctx := r.info.mctxAfter }
      let start ← IO.getNumHeartbeats
      let msg ← if used ≥ budget then pure (limitLine text) else
        match ← (ctx.runMetaM decl.lctx do
            let m ← reportGoal text before statedFalse g (budget - used)
            addMessageContext m).toBaseIO with
        | .ok m => pure m
        | .error _ => pure m!"{text.tactic} {text.alias} stopped; the report could not read the \
            goal it left."
      used := used + ((← IO.getNumHeartbeats) - start)
      let rest := pending.size - (i + 1)
      let msg := if i + 1 == maxReports && rest > 0 then
          msg ++ m!"\nThe reports stop at {maxReports} runs of one command; {rest} more runs of \
            this command left goals they do not describe."
        else msg
      logInfoAt r.info.stx msg

initialize addLinter runReportLinter

end Report
end Solcore.Prove.Tactic
