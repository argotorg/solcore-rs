import StdProofs.Scalar
import Solcore.Prove.Tactic.Trace

/-! Laws of std's generic bodies at every admitted type, each by `solcore_trace`: the mapping's
storage size and the storage reference's `Typedef.rep` (the identity `Typedef.rep` is
`identityAbs_law` in `Reps`). `InputsAdmitted` is the premise for the body's inputs. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (storageRef)

/-- The lexical context after the source parameters, in declaration order. -/
def inputContext (body : BodyInstance) : SourceSemantics.Context :=
  body.source.inputs.foldl (fun ctx b => ctx.withLocal b.id b.scheme b.schemeRequirements) body.context

abbrev InputsAdmitted (body : BodyInstance) :=
  extendBinders? body.source.owner body.context body.source.inputs = some (inputContext body)

local notation "mapImpl" => Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».id

solcore_data mapSizeBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p k v =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».signature, Sol.Std.std.StorageSize.signature,
      Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».size.signature,
      Sol.Std.std.«impl#StorageSize<mapping($0,$1)>».size.definition⟩
    [(⟨mapImpl, 0⟩, k), (⟨mapImpl, 1⟩, v)]

/-- A mapping takes one slot at every admitted key and value type. -/
theorem mapSize_law {p : Program} (_ext : Sol.Std.program.Extends p) (k v : TypeSystem.Ty)
    (valid : InputsAdmitted (mapSizeBody p k v)) (proxy : Value) (h : Heap) :
    CallOutcome (invokeBody p (mapSizeBody p k v) [] [proxy]) h (.ok (.word (Word.ofNatModulo 1))) h.evm := by
  solcore_trace

local notation "repImpl" => Sol.Std.std.«impl#Typedef<storage($0),word>».id

solcore_data storageRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<storage($0),word>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<storage($0),word>».rep.signature,
      Sol.Std.std.«impl#Typedef<storage($0),word>».rep.definition⟩ [(⟨repImpl, 0⟩, t)]

/-- The loaded storage constructor has one word of representation for every admitted payload. -/
theorem storageRep_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (storageRepBody p t)) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (storageRepBody p t) [] [storedAt t w]) h (.ok (.word w)) h.evm := by
  solcore_trace [storageRef]

end Solcore.Prove.StdLaws
