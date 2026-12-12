import StdProofs.PairOrder
import StdProofs.StorageGeneric
import StdProofs.Events
import StdProofs.Instances
import StdProofs.Reps

/-! `Eq` and `Ord` at `()` and `bytes32`, and at the structural types `Generic` derives through:
`sum<f, g>` (`solcore_sum_order`) and the pair's `==` (`solcore_pair_eq`), from the components'
registered laws given as `OrderView`s; the pair's `>` is `PairOrder`'s `solcore_pair_order`. Each
command takes the components' views, so it runs at every nesting a project derives. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command StdTypes
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary)

set_option quotPrecheck false
local notation "eqWord" => implEvidence Sol.Std.std.«impl#Eq<word>».signature [] []
local notation "eqUnit" => implEvidence Sol.Std.std.«impl#Eq<()>».signature [] []
local notation "eqB32" => implEvidence Sol.Std.std.«impl#Eq<bytes32>».signature [] []

solcore_prepare Sol.Std.std.«impl#Eq<()>».eq.definition as UnitEq
solcore_prepare Sol.Std.std.«impl#Ord<()>».gt.definition as UnitGt with evidenceDictionary [eqUnit, eqUnit]
solcore_prepare Sol.Std.std.«impl#Eq<bytes32>».eq.definition as Bytes32Eq
solcore_prepare Sol.Std.std.«impl#Ord<bytes32>».gt.definition as Bytes32Gt with evidenceDictionary [eqB32, eqB32]

section
variable {p : SourceSemantics.Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem unitEq_law (h : Heap) :
    CallOutcome (invokeBody p (UnitEq.body p) [] [.unit, .unit]) h (.ok (.bool true)) h.evm := by
  solcore_run UnitEq

@[solcore_law] theorem unitGt_law (h : Heap) :
    CallOutcome (invokeBody p (UnitGt.body p) UnitGt.evidence [.unit, .unit]) h (.ok (.bool false)) h.evm := by
  solcore_run UnitGt

@[solcore_law] theorem bytes32Eq_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes32Eq.body p) [] [RepBytes32.encode a, RepBytes32.encode b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run Bytes32Eq [RepBytes32.encode]

@[solcore_law] theorem bytes32Gt_law (a b : Word) (h : Heap) :
    CallOutcome (invokeBody p (Bytes32Gt.body p) Bytes32Gt.evidence [RepBytes32.encode a, RepBytes32.encode b]) h
      (.ok (.bool (decide (a > b)))) h.evm := by
  solcore_run Bytes32Gt [RepBytes32.encode]
end

/-- `==` on `sum<f, g>`: equal alternatives with equal payloads. -/
def sumEqual {α β : Type} (ea : α → α → Bool) (eb : β → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl a, .inl b => ea a b
  | .inr a, .inr b => eb a b
  | _, _ => false

/-- `>` on `sum<f, g>`: every `inr` is above every `inl`; within an alternative, the payloads'. -/
def sumGreater {α β : Type} (ga : α → α → Bool) (gb : β → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl a, .inl b => ga a b
  | .inl _, .inr _ => false
  | .inr _, .inl _ => true
  | .inr a, .inr b => gb a b

/-- `inl(encodeA a)` or `inr(encodeB b)` at `sum<f, g>`. -/
noncomputable def sumEncode {α β : Type} (f g : TypeSystem.Ty) (ea : α → Value) (eb : β → Value) : α ⊕ β → Value
  | .inl a => inlValue f g (ea a)
  | .inr b => inrValue f g (eb b)

/-! How `sumEqual`, `sumGreater` and `sumEncode` reduce on each side: `solcore_run` uses them
(`solcore_eval`). -/

section
variable {α β : Type} (x : α → α → Bool) (y : β → β → Bool) (a a' : α) (b b' : β)
@[solcore_eval] theorem sumEqual_inl_inl : sumEqual x y (.inl a) (.inl a') = x a a' := rfl
@[solcore_eval] theorem sumEqual_inl_inr : sumEqual x y (.inl a) (.inr b) = false := rfl
@[solcore_eval] theorem sumEqual_inr_inl : sumEqual x y (.inr b) (.inl a) = false := rfl
@[solcore_eval] theorem sumEqual_inr_inr : sumEqual x y (.inr b) (.inr b') = y b b' := rfl
@[solcore_eval] theorem sumGreater_inl_inl : sumGreater x y (.inl a) (.inl a') = x a a' := rfl
@[solcore_eval] theorem sumGreater_inl_inr : sumGreater x y (.inl a) (.inr b) = false := rfl
@[solcore_eval] theorem sumGreater_inr_inl : sumGreater x y (.inr b) (.inl a) = true := rfl
@[solcore_eval] theorem sumGreater_inr_inr : sumGreater x y (.inr b) (.inr b') = y b b' := rfl
end

@[solcore_eval] theorem sumEncode_inl {α β : Type} (f g : TypeSystem.Ty) (ea : α → Value) (eb : β → Value) (a : α) :
    sumEncode f g ea eb (.inl a) = inlValue f g (ea a) := rfl
@[solcore_eval] theorem sumEncode_inr {α β : Type} (f g : TypeSystem.Ty) (ea : α → Value) (eb : β → Value) (b : β) :
    sumEncode f g ea eb (.inr b) = inrValue f g (eb b) := rfl

/-- `()`'s value, and its `==` and `>`: always equal, never greater. -/
def unitEncode (_ : Unit) : Value := .unit
def unitEqual (_ _ : Unit) : Bool := true
def unitGreater (_ _ : Unit) : Bool := false

private def viewParts (view : Term) : CommandElabM (Term × Term × Term) := liftTermElabM do
  let model ← Term.elabTermAndSynthesize view none
  let_expr OrderView.mk _ encode equal greater _ _ := ← whnf model | throwErrorAt view "expected a closed OrderView"
  withOptions (fun opts => opts.setBool `pp.fullNames true) do
    return (← PrettyPrinter.delab encode, ← PrettyPrinter.delab equal, ← PrettyPrinter.delab greater)

private def viewCarrier (view : Term) : CommandElabM Term := liftTermElabM do
  let ty ← whnf (← inferType (← Term.elabTermAndSynthesize view none))
  let_expr OrderView t := ty | throwErrorAt view "expected an OrderView"
  withOptions (fun opts => opts.setBool `pp.fullNames true) do PrettyPrinter.delab t

/-- Prove `Eq<sum<f, g>>.eq` and `Ord<sum<f, g>>.gt` from the components' registered laws, given
as their `OrderView`s. `<name>.view` is the sum's `OrderView`, so a sum or a pair around it is
proved the same way. -/
syntax "solcore_sum_order " term:max term:max " as " ident : command

elab_rules : command
  | `(solcore_sum_order $a $b as $name) => do
    let (encA, eqA, gtA) ← viewParts a
    let (encB, eqB, gtB) ← viewParts b
    let tf ← typeSyntax (← `((OrderView.eqMember $a).goal.subject))
    let tg ← typeSyntax (← `((OrderView.eqMember $b).goal.subject))
    let (ca, cb) := (← viewCarrier a, ← viewCarrier b)
    let enc ← `(sumEncode $tf $tg $encA $encB)
    let equal ← `(sumEqual $eqA $eqB)
    let greater ← `(sumGreater $gtA $gtB)
    let eqSum ← `(implEvidence Sol.Std.std.«impl#Eq<sum($0,$1)>».signature [$tf, $tg]
      [OrderView.eqMember $a, OrderView.eqMember $b])
    let ordSum ← `(implEvidence Sol.Std.std.«impl#Ord<sum($0,$1)>».signature [$tf, $tg]
      [OrderView.ordMember $a, OrderView.ordMember $b, OrderView.eqMember $a, OrderView.eqMember $b, $eqSum])
    let viewName := mkIdentFrom name (name.getId ++ `view)
    elabCommand (← `(@[reducible] noncomputable def $viewName : OrderView ($ca ⊕ $cb) :=
      ⟨$enc, $equal, $greater, $eqSum, $ordSum⟩))
    let eqName := mkIdentFrom name (name.getId ++ `Eq)
    let gtName := mkIdentFrom name (name.getId ++ `Gt)
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Eq<sum($0,$1)>».eq.definition as $eqName at [$tf, $tg]
      with evidenceDictionary [OrderView.eqMember $a, OrderView.eqMember $b]))
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Ord<sum($0,$1)>».gt.definition as $gtName at [$tf, $tg]
      with evidenceDictionary [$eqSum, OrderView.ordMember $a, OrderView.ordMember $b,
        OrderView.eqMember $a, OrderView.eqMember $b, $eqSum]))
    for (prep, result) in [(eqName, equal), (gtName, greater)] do
      let body := mkIdent (prep.getId ++ `body)
      let dict := mkIdent (prep.getId ++ `evidence)
      let law := mkIdentFrom prep (prep.getId ++ `law)
      elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Sol.Std.program.Extends p)
          (x y : $ca ⊕ $cb) (h : Heap) :
          CallOutcome (invokeBody p ($body p) $dict [$enc x, $enc y]) h (.ok (.bool ($result x y))) h.evm := by
        cases x <;> cases y <;> solcore_run $prep:ident [unitEncode, unitEqual, unitGreater]))

/-- Prove `Eq<(f, g)>.eq` from the components' registered `Eq` laws, given as their `OrderView`s:
the pair is equal when both components are, and the second is compared only when the first is
equal. -/
syntax "solcore_pair_eq " term:max term:max " as " ident : command

elab_rules : command
  | `(solcore_pair_eq $a $b as $name) => do
    let (encA, eqA, _) ← viewParts a
    let (encB, eqB, _) ← viewParts b
    let tf ← typeSyntax (← `((OrderView.eqMember $a).goal.subject))
    let tg ← typeSyntax (← `((OrderView.eqMember $b).goal.subject))
    let (ca, cb) := (← viewCarrier a, ← viewCarrier b)
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Eq<($0,$1)>».eq.definition as $name at [$tf, $tg]
      with evidenceDictionary [OrderView.eqMember $a, OrderView.eqMember $b]))
    let body := mkIdent (name.getId ++ `body)
    let dict := mkIdent (name.getId ++ `evidence)
    let law := mkIdentFrom name (name.getId ++ `law)
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Sol.Std.program.Extends p)
        (x x' : $ca) (y y' : $cb) (h : Heap) :
        CallOutcome (invokeBody p ($body p) $dict [.product ($encA x) ($encB y), .product ($encA x') ($encB y')]) h
          (.ok (.bool ($eqA x x' && $eqB y y'))) h.evm := by
      cases first : $eqA x x' <;> solcore_run $name:ident [first, unitEncode, unitEqual]))

solcore_data unitOrder : OrderView Unit :=
  let eqMem := implEvidence Sol.Std.std.«impl#Eq<()>».signature [] []
  ⟨unitEncode, unitEqual, unitGreater, eqMem, implEvidence Sol.Std.std.«impl#Ord<()>».signature [] [eqMem]⟩

-- `sum<(), ()>`, the representation of an enum of two unit constructors, then sums and pairs
-- around it and around words.
solcore_sum_order unitOrder unitOrder as SumUnitUnit
solcore_sum_order wordOrder wordOrder as SumWordWord
solcore_sum_order uintOrder uintOrder as SumUintUint
solcore_sum_order SumUnitUnit.view wordOrder as SumSumWord
solcore_pair_eq wordOrder wordOrder as PairEqWord
solcore_pair_eq uintOrder uintOrder as PairEqUint
solcore_pair_eq SumUnitUnit.view uintOrder as PairEqSumUint
solcore_pair_order SumUnitUnit.view uintOrder as PairGtSumUint

end Solcore.Prove.StdLaws
