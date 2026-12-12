import StdProofs.Entry.Methods

/-! The typed dispatcher's spine: `spine` follows `RunDispatch.go` from the contract's method list,
prepares each edge at its actual descriptor and proves its `Walk` (`walk_single` at the last
method, `walk_pair` before it), with each method's row from `Entry/Methods`' `arm`. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Command
open Project.Entry (field data selected directCall direct prepare rootArgument payload loadContract Selected)
open SourceSemantics Dynamic Eval

/-- Follow the selected go methods and specialize each edge to its actual descriptor. -/
def spine (lib : Load.Loaded) (base table label : Ident) (goSpec : Selected) (value : Expr) :
    List Load.ContractMethod → CommandElabM (List Ident × Ident)
  | [] => do
    unless goSpec.owner == `Sol.Std.dispatch.«impl#RunDispatch<()>».go do
      throwError "method list ended before the typed dispatcher"
    prepare label base goSpec
    let ds := field label `descriptor
    data ds value
    let law := field label `walk
    elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p) :
        Walk p (invokeBody p ($(field label `body) p) $(field label `evidence) [$ds]) [] := by
      intro s _; change Runs _ s (.ok .unit) s; intro cells; solcore_run $label:ident))
    return ([], law)
  | m :: ms => do
    prepare label base goSpec
    let ds := field label `descriptor
    data ds value
    let rowLabel := field table (Name.mkSimple m.name)
    let goBody := field label `body
    let goDict := field label `evidence
    let exec := field rowLabel `Exec
    let word := field rowLabel `word
    let matchLaw := field rowLabel `matches
    let law := field label `walk
    let hit ← `(tacticSeq|
      intro s full eq why t k cells
      change selectorWord s.call.calldata = $word at eq
      change ∀ cs, CallOutcome (invokeBody p ($(field exec `body) p) $(field exec `evidence)
        [$(field rowLabel `descriptor)]) ⟨cs,s⟩ _ t at k
      dsimp only [$(field rowLabel `descriptor):term] at k
      have comparison := $matchLaw ext
      solcore_run $label:ident [$ds:term, eq])
    if ms.isEmpty then
      unless goSpec.owner == `Sol.Std.dispatch.«impl#RunDispatch<Method($0,$1,$2,$3,$4)>».go do
        throwError "expected a single-method dispatch leaf at {m.name}"
      let row ← arm lib base label rowLabel value m
      elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p) :
          Walk p (invokeBody p ($goBody p) $goDict [$ds]) [$row] := by
        apply walk_single
        · $hit
        · intro s full neq cells
          change selectorWord s.call.calldata ≠ $word at neq
          have comparison := $matchLaw ext
          solcore_run $label:ident [$ds:term, neq]))
      return ([row], law)
    else
      unless goSpec.owner == `Sol.Std.dispatch.«impl#RunDispatch<($0,$1)>».go do
        throwError "expected a method pair at {m.name}"
      let_expr Value.product head rest := value | throwError "expected method pair at {m.name}"
      let row ← arm lib base label rowLabel head m
      let tailLabel := field label `Tail
      let (later, tailLaw) ← spine lib base table tailLabel (← selected label "go") rest ms
      let rows := (row :: later).toArray
      let pass ← `(tacticSeq|
        change selectorWord s.call.calldata ≠ $word at neq
        dsimp only [$(field tailLabel `descriptor):term] at k
        have comparison := $matchLaw ext
        solcore_run $label:ident [$ds:term, neq])
      elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p) :
          Walk p (invokeBody p ($goBody p) $goDict [$ds]) [$rows:ident,*] := by
        apply walk_pair ($tailLaw ext)
        · $hit
        · intro s full neq why t k cells
          focus $pass:tacticSeq
        · intro s full neq k cells
          focus $pass:tacticSeq))
      return (row :: later, law)

end Solcore.Prove.StdLaws.Entry

namespace Solcore.Prove.Project.Entry
@[deprecated StdLaws.Entry.spine (since := "2026-12-12")] abbrev spine := @StdLaws.Entry.spine
end Solcore.Prove.Project.Entry

