import Solcore.Prove.Load.Lookup

/-!
# Facts over every extension of a program

A body is prepared at `base.extend tail` for a variable `tail` (`Prepare/Emit.lean`), so a static
check reduces over the loaded prefix `base`. `overExtensions` states such a fact at every program
`p` with `base.Extends p`: an extension is exactly an appended program (`exists_tail`).
-/

namespace Solcore.Prove.Tactic
open SourceSemantics

/-- Prefixes in all eight fields are precisely an appended program. This lets the
kernel inspect the literal prefix during a static check, with the suffix arbitrary. -/
theorem exists_tail {base p : Program} (extension : base.Extends p) :
    ∃ tail, base.extend tail = p := by
  obtain ⟨⟨fs, hf⟩, ⟨rs, hr⟩, ⟨ts, ht⟩, ⟨is_, hi⟩, ⟨ds, hd⟩, ⟨cs, hc⟩,
    ⟨bs, hb⟩, ⟨ms, hm⟩⟩ := extension
  refine ⟨⟨⟨fs, rs, ts, is_, ds, cs⟩, bs, ms⟩, ?_⟩
  cases p with | mk sig bodies methods =>
    cases sig
    simp_all [Program.extend]

/-- A property of every `base.extend tail` holds at every extension of `base`. -/
theorem overExtensions (base : Program) (property : Program → Prop)
    (onTail : ∀ tail, property (base.extend tail)) {p : Program} (extension : base.Extends p) :
    property p := by
  obtain ⟨tail, rfl⟩ := exists_tail extension
  exact onTail tail

end Solcore.Prove.Tactic
