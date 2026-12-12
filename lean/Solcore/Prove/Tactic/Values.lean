import Solcore.Prove.Tactic.Run

/-! Values and evidence built from a loaded library's ids, for any library's laws:

- `solcore_data`: a definition from loaded data that the kernel reduces (no executable code);
- `implEvidence sig types children`: the trait evidence that implementation `sig` gives at `types`,
  with `children` the evidence of its own requirements;
- `evidenceDictionary`: a dictionary of evidence, keyed by each entry's goal;
- `nominalWord id w`: the value of a one-word type `id` (`address`, `uint256`): its only constructor on
  the word `w`;
- `storageRef id t k`: a storage reference to a `t` at slot `k`. -/

namespace Solcore.Prove.Tactic
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

open Lean Meta Elab Command in
/-- Name a kernel-reducible proof term built from loaded data. Like the loader's own
constants these definitions are used by kernel reduction and need no executable code. -/
elab "solcore_data " label:ident " : " ty:term " := " rhs:term : command => liftTermElabM do
  let type ← Term.elabType ty
  let value ← Term.elabTermEnsuringType rhs type
  Term.synthesizeSyntheticMVarsNoPostponing
  let name := (← getCurrNamespace) ++ label.getId
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwErrorAt rhs "expected closed loader data"
  Load.addData name type value
  setReducibleAttribute name

/-- The trait evidence that implementation `sig` gives at `types`, with `children` the evidence of
its own requirements. -/
def implEvidence (sig : ProgramImplementationSignature) (types : List TypeSystem.Ty)
    (children : List TraitEvidence) : TraitEvidence :=
  .implementation (sig.head.applyParameters (sig.parameters.zip types)) (.declaration sig.id) children

/-- A dictionary of evidence, keyed by each entry's goal. -/
def evidenceDictionary (entries : List TraitEvidence) : EvidenceEnvironment :=
  entries.map fun e => (e.goal, e)

/-- The one-word constructor of a nullary nominal type. -/
def nominalWord (id : Resolved.DeclarationId) (w : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [], [.word], TypeSystem.Ty.nominal id []⟩ [.word w]

/-- The storage constructor is generic in the type of its contents. -/
def storageRef (id : Resolved.DeclarationId) (ty : TypeSystem.Ty) (k : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty)], [.word], TypeSystem.Ty.nominal id [ty]⟩ [.word k]

end Solcore.Prove.Tactic
