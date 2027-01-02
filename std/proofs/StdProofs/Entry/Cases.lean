import StdProofs.Entry.Rejects

/-! `solcore_entry_cases L as name` gives a theorem about one call to the runtime certified by
`solcore_prepare_entry C as L`. For the loaded program `P`, initial state `s` and `fits`
(calldata shorter than `2^256` bytes), `apply name s fits` reduces
`∃ obs, EntryTerminal P (L.Runtime.body P) [] [] s obs ∧ Q obs` to the cases below.
The property `Q : TerminalObservation → Prop` and all the cases can use facts about `s`.

- `reverted` takes the revert bytes and proves `Q` of that revert.
- In `L.rows` order, each method takes `header` (the first four bytes are its selector), then
  `zero` on a non-payable row. With `Codec.reads` these are followed, for one or more arguments,
  by `full` (the whole head is present) and `clean<i>` for each word std checks, in order from
  word 0. These are the arguments after `s fits` of `solcore_entry`'s `.reads`, up to the
  method's own premises. With no arguments the selector is the whole head. A tuple, a dynamic
  argument or a row without a codec gets just the selector and applicable value premise because
  the library has no reads theorem for it.
- A declared `fallback` takes `miss` (no selector matched), then `zero` if non-payable.

The method and fallback premises each prove the conclusion for their case. A method's case
has its name, with underscores appended if it would clash with `s`, `fits`, `Q`, `reverted`
or `fallback`. The proof uses `name.m.short` for a row with `Codec.reads` and at least one
argument, where the selector alone does not guarantee a full head. The other exact reverts
are `name.m.paid`, `name.m.at<i>`, `name.unmatched` and `name.unmatched_paid` where applicable.
The user proves the method outcomes. The theorem says nothing about a list of calls or about
a run that does not end. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Command
open Project.Entry (field)

/-- If dispatch does not miss, some row has the call's header. -/
theorem exists_row_of_not_misses {rows : List Arm} {s : Evm.State} (hit : ¬ Misses rows s) :
    ∃ row ∈ rows, s.call.calldata.take 4 = row.wire :=
  Classical.byContradiction fun none =>
    hit (.inr fun row member same => none ⟨row, member, same⟩)

private abbrev CaseBinder := TSyntax ``Lean.Parser.Term.bracketedBinder

private structure CallCases where
  pkg : Ident
  name : Ident
  ns : Name
  prog : Ident
  body : Term
  catalog : Ident
  result : Term

/-- A case theorem can share its prefix with a local name in the main theorem. -/
private def caseRef (id : Ident) : CommandElabM Ident := liftTermElabM do
  return mkCIdent (← realizeGlobalConstNoOverload id)

/-- Lift a guard or default fallback revert from the runtime at `s`. -/
private def revertCase (c : CallCases) (suffix : Name) (inputs : Array CaseBinder) (bytes run : Term) :
    CommandElabM Ident := do
  let id := field c.name suffix
  let (s, fits) := (mkIdent `s, mkIdent `fits)
  elabCommand (← `(theorem $id ($s : Evm.State) ($fits : ($s).call.calldata.length < Core.wordModulus)
      $inputs* : EntryRevertsExact $(c.prog) $(c.body) [] [] $s $bytes :=
    Certificate.revertsExact $(mkCIdent (c.ns ++ `certificate)) (.refl _) $(c.catalog) $run))
  caseRef id

/-- The miss branch, and the premise for a declared fallback. -/
private def missCase (c : CallCases) : CommandElabM (Array CaseBinder × TSyntax `tactic) := do
  let env ← getEnv
  let (s, fits, reverted) := (mkIdent `s, mkIdent `fits, mkIdent `reverted)
  let (miss, zero, paid) := (mkIdent `miss, mkIdent `zero, mkIdent `paid)
  let fallback := mkIdent `fallback
  let missB ← `(bracketedBinder| ($miss : Misses $(mkCIdent (c.ns ++ `rows)) $s))
  let zeroB ← `(bracketedBinder| ($zero : Evm.callvalue $s = Core.Word.zero))
  let defaulted := env.contains (c.ns ++ `default_zero)
  let rejects := c.ns ++ `Fallback.rejects_value
  if !defaulted && !env.contains rejects then
    let premise ← `(bracketedBinder| ($fallback : ∀ $missB:bracketedBinder, $(c.result)))
    return (#[premise], ← `(tactic| exact $fallback miss))
  let paidB ← `(bracketedBinder| ($paid : Evm.callvalue $s ≠ Core.Word.zero))
  let run ← if defaulted then `($(mkCIdent (c.ns ++ `default_value)) (.refl _) $s $fits $miss $paid)
    else `(Certificate.miss $(mkCIdent (c.ns ++ `certificate)) (.refl _) $fits $miss _ _
      ($(mkCIdent rejects) (.refl _) (enter $s) $paid))
  let withValue ← revertCase c `unmatched_paid #[missB, paidB] (← `(nonpayableBytes)) run
  let (premises, withoutValue) ← if defaulted then do
      let run ← `($(mkCIdent (c.ns ++ `default_zero)) (.refl _) $s $fits $miss $zero)
      let id ← revertCase c `unmatched #[missB, zeroB] (← `(defaultFallbackBytes)) run
      pure (#[], ← `(tactic| exact ⟨_, $id $s $fits miss zero, $reverted _⟩))
    else do
      let premise ← `(bracketedBinder| ($fallback : ∀ $missB:bracketedBinder $zeroB:bracketedBinder, $(c.result)))
      pure (#[premise], ← `(tactic| exact $fallback miss zero))
  return (premises, ← `(tactic| (
    by_cases zero : Evm.callvalue $s = Core.Word.zero
    · $withoutValue:tactic
    · exact ⟨_, $withValue $s $fits miss zero, $reverted _⟩)))

/-- Build the premise and the proof from the same ordered guards. Each guard gives its
hypothesis on success and the application of the corresponding revert theorem on failure. -/
private def rowCase (c : CallCases) (arm : Name) (tag : Ident) : CommandElabM (CaseBinder × TSyntax `tactic) := do
  let env ← getEnv
  let m := Name.mkSimple arm.getString!
  let row := Syntax.mkStrLit arm.getString!
  let (s, fits, reverted) := (mkIdent `s, mkIdent `fits, mkIdent `reverted)
  let headerB ← `(bracketedBinder| ($(mkIdent `header) : ($s).call.calldata.take 4 = $(mkCIdent (arm ++ `wire))))
  -- The proof's locals must not shadow a method called `zero`, `full` or `clean0`.
  let zero := mkIdent (← MonadQuotation.addMacroScope `zero)
  let full := mkIdent (← MonadQuotation.addMacroScope `full)
  let mut guards : Array (Ident × Term × Term) := #[]
  let rejects := arm ++ `rejects_value
  let nonpayable := env.contains rejects
  if nonpayable then
    let paid := mkIdent `paid
    let paidB ← `(bracketedBinder| ($paid : Evm.callvalue $s ≠ Core.Word.zero))
    let run ← `(($(mkCIdent (arm ++ `selected)) (.refl _) $s $fits $(mkIdent `header)).2 _ _
      ($(mkCIdent rejects) (.refl _) (enter $s) $paid))
    let id ← revertCase c (m ++ `paid) #[headerB, paidB] (← `(nonpayableBytes)) run
    guards := guards.push (zero, ← `(Evm.callvalue $s = Core.Word.zero), ← `($id $s $fits header $zero))
  let codec := arm ++ `Codec
  if env.contains (codec ++ `reads) then
    let some words := (codecWords.getState env).find? arm
      | throwErrorAt c.pkg "no argument words for {arm}.Codec.reads"
    unless words.isEmpty do
      let value := if nonpayable then #[zero] else #[]
      let offset (i : Nat) := Syntax.mkNumLit (toString (4 + 32 * i))
      let short := field c.name (m ++ `short)
      entryRejects c.pkg row none short
      guards := guards.push (full, ← `($(offset words.size) ≤ ($s).call.calldata.length),
        ← `($(← caseRef short) $s $fits header $value* (Nat.not_le.mp $full)))
      let mut clean : Array Ident := #[]
      for i in [:words.size] do
        let some (check, _) := words[i]!.2 | continue
        let bad := field c.name (m ++ Name.mkSimple s!"at{i}")
        entryRejects c.pkg row (some i) bad
        -- `Codec.dirty` rejects any dirty address. Only `dirty<i>` needs earlier checks.
        let earlier := if env.contains (codec ++ Name.mkSimple s!"dirty{i}") then clean else #[]
        let h := mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"clean{i}"))
        guards := guards.push (h, ← `($(mkCIdent check) (wordAt $s $(offset i))),
          ← `($(← caseRef bad) $s $fits header $value* $full $earlier* $h))
        clean := clean.push h
  let mut inputs := #[headerB]
  let mut steps := #[]
  for (h, test, run) in guards do
    inputs := inputs.push (← `(bracketedBinder| ($(mkIdent h.getId.eraseMacroScopes) : $test)))
    steps := steps.push (← `(tactic| by_cases $h:ident : $test))
    steps := steps.push (← `(tactic| case neg => exact ⟨_, $run, $reverted _⟩))
  let premise ← `(bracketedBinder| ($tag : ∀ $inputs:bracketedBinder*, $(c.result)))
  let args := guards.map (·.1)
  steps := steps.push (← `(tactic| exact $tag header $args*))
  return (premise, ← `(tactic| · $steps;*))

/-- Split a witness of membership in the prepared list into its rows, in order. -/
private def hitCase (rows : Ident) (branches : Array (TSyntax `tactic)) : CommandElabM (TSyntax `tactic) := do
  if branches.isEmpty then return ← `(tactic| exact False.elim (List.not_mem_nil member))
  let pats := Array.replicate branches.size (← `(rcasesPat| $(mkIdent `rfl):ident))
  let split ← `(tactic| rcases member with $pats:rcasesPat|*)
  return ← `(tactic| (
    simp only [$rows:term, List.mem_cons, List.not_mem_nil, or_false] at member
    $split:tactic
    ($branches;*)))

elab "solcore_entry_cases " pkg:ident " as " name:ident : command => do
  let some (ns, p, arms) ← liftTermElabM do
      let cert? ← try some <$> realizeGlobalConstNoOverloadWithInfo (field pkg `certificate) catch _ => pure none
      let some cert := cert? | return none
      let_expr Certificate p _ := ← inferType (Lean.mkConst cert) | return none
      let some p := p.constName? | return none
      let ns := cert.getPrefix
      let env ← getEnv
      unless env.contains (ns ++ `rows) && env.contains (ns ++ `Runtime.body) do return none
      let rows ← Solcore.Prove.Tactic.Helpers.spine (Lean.mkConst (ns ++ `rows))
      let mut arms := #[]
      for row in rows do
        let some n := row.consumeMData.constName? | return none
        let arm := n.getPrefix
        unless n == arm ++ `row && env.contains (arm ++ `selected) do return none
        arms := arms.push arm
      return some (ns, p, arms)
    | throwErrorAt pkg "{pkg} is not the label of a prepared entry"
  let current ← getCurrNamespace
  let target := if (`_root_).isPrefixOf name.getId then name.getId.replacePrefix `_root_ .anonymous
    else current ++ name.getId
  let env ← getEnv
  if env.contains target || env.contains (mkPrivateName env target) then
    throwErrorAt name "{name} is already declared"
  let prog := mkCIdent p
  let body ← `($(mkCIdent (ns ++ `Runtime.body)) $prog)
  let rows := mkCIdent (ns ++ `rows)
  let (s, fits, Q, reverted) := (mkIdent `s, mkIdent `fits, mkIdent `Q, mkIdent `reverted)
  let result ← `(∃ obs, EntryTerminal $prog $body [] [] $s obs ∧ $Q obs)
  let c : CallCases := { pkg, name, ns, prog, body, catalog := mkCIdent (p.getPrefix ++ `faultCatalog), result }
  let (fallback, unmatched) ← missCase c
  let methods := arms.map fun arm => Name.mkSimple arm.getString!
  let mut premises := #[]
  let mut branches := #[]
  for arm in arms, m in methods do
    let mut tag := m
    if [`s, `fits, `Q, `reverted, `fallback].contains tag then
      tag := tag.appendAfter "_"
      while methods.contains tag do tag := tag.appendAfter "_"
    let (premise, branch) ← rowCase c arm (mkIdent tag)
    premises := premises.push premise
    branches := branches.push branch
  let hit ← hitCase rows branches
  elabCommand (← `(theorem $name ($s : Evm.State) ($fits : ($s).call.calldata.length < Core.wordModulus)
      {$Q : TerminalObservation → Prop} ($reverted : ∀ bytes : Evm.Bytes, $Q (.revert bytes))
      $premises* $fallback* : $result := by
    by_cases miss : Misses $rows $s
    · $unmatched:tactic
    · obtain ⟨row, member, header⟩ := exists_row_of_not_misses miss
      $hit:tactic))

end Solcore.Prove.StdLaws.Entry
