import StdProofs.Comparison

/-! Lexicographic `>` on pairs, from the registered `Eq` and `Ord` laws of the components. -/

namespace Solcore.Prove.StdLaws
open Lean Meta Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary)

/-- Runtime encoding and pure observations of a component's chosen Eq and Ord methods. -/
structure OrderView (α : Type) where
  encode : α → Value
  equal : α → α → Bool
  greater : α → α → Bool
  eqMember : TraitEvidence
  ordMember : TraitEvidence

private def wordOrderView (encode : Word → Value) (eqSig ordSig : ProgramImplementationSignature) :
    OrderView Word :=
  let eqMem := implEvidence eqSig [] []
  ⟨encode, fun a b => decide (a = b), fun a b => decide (a > b),
    eqMem, implEvidence ordSig [] [eqMem]⟩

solcore_data wordOrder : OrderView Word := wordOrderView Value.word
  Sol.Std.std.«impl#Eq<word>».signature Sol.Std.std.«impl#Ord<word>».signature
solcore_data uintOrder : OrderView Word := wordOrderView uintValue
  Sol.Std.std.«impl#Eq<uint256>».signature Sol.Std.std.«impl#Ord<uint256>».signature

private def operations (view : Term) : CommandElabM (Term × Term × Term) := liftTermElabM do
  let model ← Term.elabTermAndSynthesize view none
  let_expr OrderView.mk _ encode equal greater _ _ := ← whnf model | throwErrorAt view "expected a closed OrderView"
  withOptions (fun opts => opts.setBool `pp.fullNames true) do
    return (← PrettyPrinter.delab encode, ← PrettyPrinter.delab equal, ← PrettyPrinter.delab greater)

/-- Derive lexicographic comparison from the registered component comparison laws. -/
syntax "solcore_pair_order " term:max term:max " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_pair_order $a $b as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let (encA, equal, gtA) ← operations a
    let (encB, _, gtB) ← operations b
    let eqA ← `(OrderView.eqMember $a)
    let eqB ← `(OrderView.eqMember $b)
    let types ← `([($eqA).goal.subject, ($eqB).goal.subject])
    let pair ← `(implEvidence Sol.Std.std.«impl#Eq<($0,$1)>».signature $types [$eqA, $eqB])
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#Ord<($0,$1)>».gt.definition as $name in $base at $types
      with evidenceDictionary [$pair, OrderView.ordMember $a, OrderView.ordMember $b, $eqA, $eqB, $pair]))
    let body := mkIdent (name.getId ++ `body)
    let dict := mkIdent (name.getId ++ `evidence)
    let law := mkIdentFrom name (name.getId ++ `law)
    elabCommand (← `(@[solcore_law] theorem $law {p : Program} (ext : Program.Extends $base p)
        (x x' : _) (y y' : _) (h : Heap) :
        CallOutcome (invokeBody p ($body p) $dict
          [.product ($encA x) ($encB y), .product ($encA x') ($encB y')]) h
          (.ok (.bool ($gtA x x' || ($equal x x' && $gtB y y')))) h.evm := by
      cases gt : $gtA x x' <;> cases eq : $equal x x' <;>
        solcore_run $name:ident [gt, eq]))

solcore_pair_order wordOrder wordOrder as PairGt

end Solcore.Prove.StdLaws
