import StdProofs.Entry.Codec
import StdProofs.Entry.Command

/-! `solcore_entry_rejects` gives `EntryRevertsExact` at the runtime on a row `m` of separate
one-word arguments. Both forms take calldata shorter than `2^256` bytes that starts with the
row's selector, and zero value on a non-payable row.

`solcore_entry_rejects C["m"] short as name` lifts `Codec.truncated`. With `n` arguments (`n ≥ 1`),
calldata shorter than `4 + 32n` bytes reverts with `errorBytes truncatedSelector`.

`solcore_entry_rejects C["m"] at i as name` gives the error of argument `i` (from 0) when the
calldata holds the whole head and the argument's word fails std's check. Over the reads form
(`Entry/Codec`) it lifts `Codec.dirty<i>`, which also takes the checked arguments before `i` clean.
std decodes left to right, and the first malformed word decides the error. On a row of `uint256`
and `address` words it lifts `Codec.dirty`. Every dirty address gives the same error, so it takes
no premise on the other arguments. -/

namespace Solcore.Prove.StdLaws

theorem FlatArgs.read_address_none {s : Evm.State} {i : Nat} (dirty : ¬ AddressClean (wordAt s i)) :
    FlatArgs.address.read s i = none := by
  rw [FlatArgs.read_address, ite_eq_right (fun lt => dirty ((addressClean_iff _).mpr lt))]

theorem FlatArgs.read_pair_none_left {a b : FlatArgs} {s : Evm.State} {i : Nat} (left : a.read s i = none) :
    (a.pair b).read s i = none := by
  rw [FlatArgs.read_pair, left]
  rfl

theorem FlatArgs.read_pair_none_right {a b : FlatArgs} {s : Evm.State} {i j : Nat} (next : i + a.width = j)
    (right : b.read s j = none) : (a.pair b).read s i = none := by
  rw [FlatArgs.read_pair, next, right]
  cases a.read s i <;> rfl

end Solcore.Prove.StdLaws

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Term Command
open Project.Entry SourceSemantics Dynamic Eval

/-- The words a static shape `e` holds from the offset `i`, and the proof that it reads `none` there
when its word at the offset `j` is a dirty address (`dirty`). -/
private partial def noneProof (e : Expr) (i j : Nat) : TermElabM (Nat × Option Term) := do
  let e ← whnfD e
  if e.isConstOf ``FlatArgs.address then
    return (1, ← if i == j then some <$> `(FlatArgs.read_address_none $(mkIdent `dirty)) else pure none)
  if e.isConstOf ``FlatArgs.uint then return (1, none)
  if e.isConstOf ``FlatArgs.unit then return (0, none)
  let_expr FlatArgs.pair a b := e | throwError "expected a static shape, got {e}"
  let (na, pa) ← noneProof a i j
  let next := i + 32 * na
  let (nb, pb) ← noneProof b next j
  let proof ← match pa, pb with
    | some t, _ => some <$> `(FlatArgs.read_pair_none_left $t)
    | none, some t => some <$> `(FlatArgs.read_pair_none_right (j := $(Syntax.mkNumLit (toString next))) rfl $t)
    | none, none => pure none
  return (na + nb, proof)

/-- States as `name` the exact revert of the row `row` of the entry `pkg`: for calldata shorter
than the head when `index` is `none`, and for a word std's decoder rejects at that argument
otherwise. -/
def entryRejects (pkg : Ident) (row : StrLit) (index : Option Nat) (name : Ident) : CommandElabM Unit := do
  let m := row.getString
  let (certName, p) ← liftTermElabM do
    let certName ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom pkg (pkg.getId ++ `certificate))
    let_expr Certificate p _ := ← inferType (Lean.mkConst certName) | throwErrorAt pkg "expected an entry certificate"
    let some p := p.constName? | throwErrorAt pkg "expected a loaded program"
    return (certName, p)
  let ns := certName.getPrefix
  let arm := ns ++ `Methods ++ Name.mkSimple m
  let env ← getEnv
  unless env.contains (arm ++ `selected) do throwErrorAt row "no certified entry row {m} in {pkg}"
  let codec := arm ++ `Codec
  -- `codecWords` also lists the words of a static tuple among several parameters.
  -- `short` takes the separate arguments of `Codec.reads`.
  let words := (codecWords.getState env).find? arm
  let some words := words.filter (fun _ => index.isSome || env.contains (codec ++ `reads)) | do
    unless env.contains (codec ++ `wire) do
      match (codecGaps.getState env).find? arm with
      | some why => throwErrorAt row "the row {arm} has no entry codec: `solcore_prepare_entry` builds one from \
          the row's dictionary, and it does not take {why}"
      | none => throwErrorAt row "the row {arm} has no entry codec"
    throwErrorAt row "{m} takes a tuple or a dynamic value: `solcore_entry_rejects` takes rows of one-word arguments"
  let offset (k : Nat) := Syntax.mkNumLit (toString (4 + 32 * k))
  let size := offset words.size
  let (s, fits, header, zero, cells) := (mkIdent `s, mkIdent `fits, mkIdent `header, mkIdent `zero, mkIdent `cells)
  let ext := mkCIdent (p.getPrefix ++ `extends)
  let (inputs, error, lifted) ← match index with
    | none => do
      if words.isEmpty then
        throwErrorAt row "{m} takes no argument, so no calldata with its selector is shorter than its head"
      let short := mkIdent `short
      let input ← `(bracketedBinder| ($short : ($s).call.calldata.length < $size))
      -- `truncated` takes 4 plus the decoder's shape width or the arguments' head size.
      let shortP ← `(by
        have bound : ($s).call.calldata.length % Core.wordModulus < $size := by rwa [Nat.mod_eq_of_lt $fits]
        exact Nat.lt_of_lt_of_eq bound (by decide))
      let lifted ← `($(mkCIdent (codec ++ `truncated)) $ext _ _ _ ⟨$cells, enter $s⟩ $shortP)
      pure (#[input], ``truncatedSelector, lifted)
    | some i => do
      let some (ty, check) := words[i]?
        | throwErrorAt row "{m} takes {words.size} arguments: there is no argument {i}"
      let some (check, error) := check
        | throwErrorAt row "the argument {i} of {m} is of type {ty}: std's decoder takes every word of it, so none \
            is malformed"
      let (full, dirty) := (mkIdent `full, mkIdent `dirty)
      let fullB ← `(bracketedBinder| ($full : $size ≤ ($s).call.calldata.length))
      let dirtyB ← `(bracketedBinder| ($dirty : ¬ $(mkCIdent check) (wordAt $s $(offset i))))
      let fullP ← `(by change $size ≤ ($s).call.calldata.length % Core.wordModulus; rwa [Nat.mod_eq_of_lt $fits])
      -- `dirty<i>` takes the checks before `i`. `dirty` takes a proof that the static head reads `none`.
      let dirtyI := codec ++ Name.mkSimple s!"dirty{i}"
      let (cleans, lifted) ← if env.contains dirtyI then do
          let earlier := (List.range i).toArray.filterMap fun k => (words[k]!.2.map (k, ·.1))
          let cleans ← earlier.mapM fun (k, c) => do
            `(bracketedBinder| ($(mkIdent (Name.mkSimple s!"clean{k}")) : $(mkCIdent c) (wordAt $s $(offset k))))
          let args := earlier.map fun (k, _) => mkIdent (Name.mkSimple s!"clean{k}")
          pure (cleans, ← `($(mkCIdent dirtyI) $ext _ _ _ ⟨$cells, enter $s⟩ $fullP $args* $dirty))
        else do
          let some shapeOf ← liftTermElabM do
              let some info := env.find? (codec ++ `dirty) | return none
              forallTelescope info.type fun xs _ => do
                let some d := xs.back? | return none
                let_expr Eq _ lhs _ := ← inferType d | return none
                let_expr FlatArgs.read shape _ _ := lhs | return none
                let (_, proof) ← noneProof shape 4 (4 + 32 * i)
                return proof
            | throwErrorAt row "the row {arm} has no theorem that a malformed argument {i} reverts"
          pure (#[], ← `($(mkCIdent (codec ++ `dirty)) $ext _ _ _ ⟨$cells, enter $s⟩ $fullP $shapeOf))
      pure (#[fullB] ++ cleans ++ #[dirtyB], error, lifted)
  let nonpayable := env.contains (arm ++ `rejects_value)
  let zeroB ← if nonpayable then pure #[← `(bracketedBinder| ($zero : Evm.callvalue $s = Core.Word.zero))]
    else pure #[]
  let zeroArg := if nonpayable then #[zero] else #[]
  let prog := mkCIdent p
  let errorId := mkCIdent error
  elabCommand (← `(theorem $name ($s : Evm.State) ($fits : ($s).call.calldata.length < Core.wordModulus)
      ($header : ($s).call.calldata.take 4 = $(mkCIdent (arm ++ `wire))) $zeroB* $inputs* :
      EntryRevertsExact $prog ($(mkCIdent (ns ++ `Runtime.body)) $prog) [] [] $s (errorBytes $errorId) := by
    apply Certificate.revertsExact $(mkCIdent certName) (.refl _) $(mkCIdent (p.getPrefix ++ `faultCatalog))
      (t := selectorState $errorId (enter $s))
    apply ($(mkCIdent (arm ++ `selected)) (.refl _) $s $fits $header).2
    apply $(mkCIdent (arm ++ `from_doExec)) (.refl _) (enter $s) $zeroArg*
    intro $cells:ident
    exact $lifted))

elab "solcore_entry_rejects " pkg:ident "[" row:str "]" " at " i:num " as " name:ident : command =>
  entryRejects pkg row (some i.getNat) name

elab "solcore_entry_rejects " pkg:ident "[" row:str "]" &" short " " as " name:ident : command =>
  entryRejects pkg row none name

end Solcore.Prove.StdLaws.Entry
