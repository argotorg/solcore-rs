import Solcore.Prove.Tactic.Run

/-! Values and evidence built from a loaded library's ids, for any library's laws. -/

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

def discharge (sig : ProgramImplementationSignature) (types : List TypeSystem.Ty)
    (children : List TraitEvidence) : TraitEvidence :=
  .implementation (sig.head.applyParameters (sig.parameters.zip types)) (.declaration sig.id) children

def evidenceDictionary (entries : List TraitEvidence) : EvidenceEnvironment :=
  entries.map fun e => (e.goal, e)

/-- The one-word constructor of a nullary nominal type. -/
def wrapped (id : Resolved.DeclarationId) (w : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [], [.word], TypeSystem.Ty.nominal id []⟩ [.word w]

/-- The storage constructor is generic in the type of its contents. -/
def storageRef (id : Resolved.DeclarationId) (ty : TypeSystem.Ty) (k : Word) : Value :=
  .constructed ⟨⟨id, 0⟩, [(⟨id, 0⟩, ty)], [.word], TypeSystem.Ty.nominal id [ty]⟩ [.word k]

end Solcore.Prove.Tactic
