import Solcore.Syntax.Unchecked

namespace Solcore.Frontend.SourceChecks
open Syntax

/-- The ordinary unchecked-block pass also records comptime annotations outside named
functions, including constructor and fallback bodies. A prepared function can carry these
binder spans in its own comptimeLets when it is assembled from a written block. -/
def markWithComptimeLets (fuel : Nat) (starts : List Nat) (file : ParsedFile) :
    Except Unchecked.Error (ParsedFile × List SourceSpan) := do
  let (items, (unclaimed, marks)) ← (file.items.mapM (Unchecked.topItem fuel)).run (starts, [])
  match unclaimed with
  | [] => return ({file with items}, marks)
  | b :: _ => throw (.notStatement b)

theorem markWithComptimeLets_fst (fuel : Nat) (starts : List Nat) (file : ParsedFile) :
    (markWithComptimeLets fuel starts file).map Prod.fst = Unchecked.mark fuel starts file := by
  unfold markWithComptimeLets Unchecked.mark
  cases h : (file.items.mapM (Unchecked.topItem fuel)).run (starts, []) with
  | error => rfl
  | ok result =>
    obtain ⟨_, (_ | ⟨_, _⟩), _⟩ := result <;> rfl

end Solcore.Frontend.SourceChecks
