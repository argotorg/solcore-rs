import Solcore.Prove.Tactic.Run

/-!
# Storage entries that do not collide

A mapping's entry for `key` lives at a hashed slot, `hash base key`, which a run over symbolic
keys does not compute. `EntriesApart hash fields entries` is the premise a run of a contract needs
about the entries it reads and writes: each lies at or past slot `fields` (past every slot of the
contract's fields), and two different `(base, key)` pairs have different slots. It speaks of the
listed entries only. It is false in two ways: two listed entries share a slot (a hash
collision), or a listed entry's slot falls among the contract's fields (below `fields`).

* `EntriesApart.ne_field`, `EntriesApart.field_ne` and `EntriesApart.ne` give the facts
  `x ≠ y` a storage read past a write needs.
* `solcore_apart` closes such a goal from an `EntriesApart` hypothesis in the context, a
  contract's premise that unfolds to one included.
* `apartPremises` records each contract's premise (std's `solcore_apart C as Apart` adds one);
  `solcore_outcomes` takes it for the contract's runs.
-/

namespace Solcore.Prove.Tactic
open Lean Meta Elab Tactic
open Core (Word)

/-- The entries `(base, key)` lie at or past slot `fields`, and different pairs have different
slots. -/
def EntriesApart (hash : Word → Word → Word) (fields : Nat) (entries : List (Word × Word)) : Prop :=
  (∀ e ∈ entries, fields ≤ (hash e.1 e.2).val) ∧
    ∀ a ∈ entries, ∀ b ∈ entries, a ≠ b → hash a.1 a.2 ≠ hash b.1 b.2

namespace EntriesApart
variable {hash : Word → Word → Word} {fields : Nat} {entries : List (Word × Word)}

/-- A listed entry is not a slot below `fields`. -/
theorem ne_field (apart : EntriesApart hash fields entries) {base key x : Word}
    (mem : (base, key) ∈ entries) (below : x.val < fields) : hash base key ≠ x := by
  intro same
  have past := apart.1 _ mem
  rw [same] at past
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le below past)

theorem field_ne (apart : EntriesApart hash fields entries) {base key x : Word}
    (mem : (base, key) ∈ entries) (below : x.val < fields) : x ≠ hash base key :=
  Ne.symm (apart.ne_field mem below)

/-- Two listed entries with different pairs have different slots. -/
theorem ne (apart : EntriesApart hash fields entries) {b₁ k₁ b₂ k₂ : Word}
    (mem₁ : (b₁, k₁) ∈ entries) (mem₂ : (b₂, k₂) ∈ entries) (differ : (b₁, k₁) ≠ (b₂, k₂)) :
    hash b₁ k₁ ≠ hash b₂ k₂ :=
  apart.2 _ mem₁ _ mem₂ differ

theorem pair_of_base {b₁ k₁ b₂ k₂ : Word} (differ : b₁ ≠ b₂) : (b₁, k₁) ≠ (b₂, k₂) :=
  fun same => differ (congrArg Prod.fst same)

theorem pair_of_key {b₁ k₁ b₂ k₂ : Word} (differ : k₁ ≠ k₂) : (b₁, k₁) ≠ (b₂, k₂) :=
  fun same => differ (congrArg Prod.snd same)

/-- Fewer entries are apart when more are. -/
theorem mono {fewer : List (Word × Word)} (apart : EntriesApart hash fields entries)
    (sub : ∀ e ∈ fewer, e ∈ entries) : EntriesApart hash fields fewer :=
  ⟨fun e mem => apart.1 e (sub e mem),
    fun a ma b mb differ => apart.2 a (sub a ma) b (sub b mb) differ⟩

end EntriesApart

/-- Each contract's premise: the loaded contract and a definition `Apart entries` that unfolds
to `EntriesApart hash fields entries`. -/
initialize apartPremises : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (c, a) => m.insert c a
    addImportedFn := fun modules => modules.foldl (fun m entries =>
      entries.foldl (fun m (c, a) => m.insert c a) m) {} }

/-! ## Proving a slot fact from a premise -/

/-- A premise in the context: the hypothesis, its hash, its field count and its entries. -/
structure ApartHyp where
  proof : Expr
  hash : Expr
  fields : Expr
  entries : Array (Expr × Expr)

/-- The pairs of a list literal of `(base, key)` pairs. -/
def pairsOf? (list : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  let some items ← getListLit? list | return none
  let mut out := #[]
  for item in items do
    let_expr Prod.mk _ _ b k := item | return none
    out := out.push (b, k)
  return some out
where
  getListLit? (e : Expr) : MetaM (Option (Array Expr)) := do
    let mut acc := #[]
    let mut cur := (← instantiateMVars e).consumeMData
    -- A list literal is at most as long as the expression is large.
    for _ in [:cur.approxDepth.toNat + 1] do
      match_expr cur with
      | List.nil _ => return some acc
      | List.cons _ x rest =>
        acc := acc.push x
        cur := rest.consumeMData
      | _ => return none
    return none

/-- The premises in the local context: hypotheses whose type unfolds, through reducible
definitions such as a contract's `Apart`, to `EntriesApart hash fields entries`. -/
def apartHyps : MetaM (Array ApartHyp) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars d.type)
    let_expr EntriesApart hash fields entries := type | continue
    let some pairs ← pairsOf? entries | continue
    out := out.push ⟨d.toExpr, hash, fields, pairs⟩
  return out

/-- A premise in the local context whose entries are not a list literal. -/
def unlisted? : MetaM (Option Name) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars d.type)
    let_expr EntriesApart _ _ entries := type | continue
    if (← pairsOf? entries).isNone then return some d.userName
  return none

/-- `(base, key)` when `e` is `hash base key`. -/
def entryOf? (hash e : Expr) : Option (Expr × Expr) :=
  if e.isApp && e.appFn!.isApp && e.appFn!.appFn! == hash then some (e.appFn!.appArg!, e.appArg!)
  else none

/-- The number of a closed word with no hash in it, such as a field's slot. -/
def closedWord? (hash e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar || (e.find? (· == hash)).isSome then return none
  let n ← whnfD (← mkAppM ``Fin.val #[e])
  getNatValue? n

/-- A proof that `pair` is the `i`-th element of the list literal `list`. -/
def memProof (list pair : Expr) : Nat → MetaM Expr
  | 0 => do
    let_expr List.cons α x rest := list | throwError "expected a list literal"
    return mkApp3 (mkConst ``List.Mem.head [Level.zero]) α x rest
  | i + 1 => do
    let_expr List.cons α x rest := list | throwError "expected a list literal"
    let inner ← memProof rest pair i
    return mkApp5 (mkConst ``List.Mem.tail [Level.zero]) α pair x rest inner

/-- The position of `(b, k)` among a premise's entries, up to reducible unfolding. -/
def position? (hyp : ApartHyp) (b k : Expr) : MetaM (Option Nat) := do
  for i in [:hyp.entries.size] do
    let (b', k') := hyp.entries[i]!
    if (← withReducible (isDefEq b b')) && (← withReducible (isDefEq k k')) then return some i
  return none

/-- `(b, k) ∈ entries` from a premise, if it lists the pair. -/
def membership? (hyp : ApartHyp) (b k : Expr) : MetaM (Option Expr) := do
  let some i ← position? hyp b k | return none
  let type ← whnfR (← inferType hyp.proof)
  let_expr EntriesApart _ _ list := type | return none
  let pair ← mkAppM ``Prod.mk #[b, k]
  let proof ← memProof list pair i
  return some (← mkExpectedTypeHint proof (← mkAppM ``Membership.mem #[list, pair]))

/-- A proof of `x ≠ y` for two words: a hypothesis (matched up to reducible unfolding, so that a
slot such as `mapSlot b k` is never unfolded), a decision on two closed words, or a premise in
`hyps` for an entry against a field's slot or another entry. `fuel` bounds the bases it
compares. -/
def proveNe (hyps : Array ApartHyp) (fuel : Nat) (x y : Expr) : MetaM (Option Expr) := do
  let goal ← mkAppM ``Ne #[x, y]
  if let some d ← withReducible (findLocalDeclWithType? goal) then return some (mkFVar d)
  if let some d ← withReducible (findLocalDeclWithType? (← mkAppM ``Ne #[y, x])) then
    return some (← mkAppM ``Ne.symm #[mkFVar d])
  match fuel with
  | 0 => return none
  | fuel + 1 =>
  for hyp in hyps do
    match entryOf? hyp.hash x, entryOf? hyp.hash y with
    | some (b, k), none =>
      let some mem ← membership? hyp b k | continue
      let some v ← closedWord? hyp.hash y | continue
      let below ← mkDecideProof (← mkLt (← mkAppM ``Fin.val #[y]) hyp.fields)
      unless (← whnfD (← mkAppM ``Nat.blt #[mkNatLit v, hyp.fields])).isConstOf ``Bool.true do continue
      return some (← mkAppM ``EntriesApart.ne_field #[hyp.proof, mem, below])
    | none, some (b, k) =>
      let some mem ← membership? hyp b k | continue
      let some v ← closedWord? hyp.hash x | continue
      unless (← whnfD (← mkAppM ``Nat.blt #[mkNatLit v, hyp.fields])).isConstOf ``Bool.true do continue
      let below ← mkDecideProof (← mkLt (← mkAppM ``Fin.val #[x]) hyp.fields)
      return some (← mkAppM ``EntriesApart.field_ne #[hyp.proof, mem, below])
    | some (b₁, k₁), some (b₂, k₂) =>
      let some m₁ ← membership? hyp b₁ k₁ | continue
      let some m₂ ← membership? hyp b₂ k₂ | continue
      let differ ← do
        if let some d ← proveNe hyps fuel b₁ b₂ then
          pure (some (← mkAppOptM ``EntriesApart.pair_of_base #[none, some k₁, none, some k₂, some d]))
        else if let some d ← proveNe hyps fuel k₁ k₂ then
          pure (some (← mkAppOptM ``EntriesApart.pair_of_key #[some b₁, none, some b₂, none, some d]))
        else pure none
      let some differ := differ | continue
      return some (← mkAppM ``EntriesApart.ne #[hyp.proof, m₁, m₂, differ])
    | none, none =>
      let some a ← closedWord? hyp.hash x | continue
      let some b ← closedWord? hyp.hash y | continue
      if a == b then continue
      return some (← mkDecideProof goal)
  return none

/-- `(x, y)` of a goal `x ≠ y` or `¬x = y`. -/
def sidesOfNe? (goal : Expr) : Option (Expr × Expr) :=
  match goal.ne? with
  | some (_, x, y) => some (x, y)
  | none => match goal.not? with
    | some q => match q.eq? with
      | some (_, x, y) => some (x, y)
      | none => none
    | none => none

/-- Close a goal `x ≠ y` between storage slots from a premise `EntriesApart` (or a contract's
premise, which unfolds to one) in the context: an entry against a field's slot, or two entries
whose pairs differ in their bases or in keys a hypothesis tells apart. -/
elab "solcore_apart" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (x, y) := (sidesOfNe? type).orElse fun _ => sidesOfNe? (type.headBeta) |
    throwError "solcore_apart: expected a goal `x ≠ y`"
  let hyps ← apartHyps
  if hyps.isEmpty then
    if let some name ← unlisted? then
      throwError "solcore_apart: the premise `{name}` does not write out its entries as a list \
        `[(base, key), …]`, which solcore_apart needs; `EntriesApart.ne_field`, `.field_ne` and \
        `.ne` take a membership proof instead"
    throwError "solcore_apart: no premise `EntriesApart` in the context"
  let some proof ← proveNe hyps 4 x y |
    throwError "solcore_apart: the premises in the context do not set these slots apart{indentExpr x}{indentExpr y}"
  goal.assign proof
  replaceMainGoal []

end Solcore.Prove.Tactic
