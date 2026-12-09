import StdProofs.Scalar

/-! Laws of std's generic bodies at every admitted type: the mapping's storage size, the identity
`Typedef.rep`, and the storage reference's `Typedef.rep`. -/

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
  let body := mapSizeBody p k v
  let root : StatementId := ⟨⟨mapImpl, 0⟩⟩
  let expr : ExpressionId := ⟨⟨mapImpl, 1⟩⟩
  let r : IntegerLiteralResolution := ⟨1, .word, ⟨0⟩⟩
  have ret : body.source.lookupStatement? root =
      some ⟨root, Load.emptySpan, _, .returnStmt (some expr)⟩ := rfl
  have lit : body.source.lookupExpression? expr =
      some ⟨expr, Load.emptySpan, .word, .integerLiteral (.decimal "1") r, [⟨0⟩], [], none⟩ := rfl
  have evidence : requirementProves (inputContext (mapSizeBody p k v)) r.requirement
      (ProgramSignatures.builtinIntPredicate r.targetType) = true := rfl
  have value : integerLiteralValue? (.decimal "1") r = some (.word (Word.ofNatModulo 1)) := rfl
  let binder : TypedBinder :=
    { id := ⟨mapImpl, 0⟩, name := "x", scheme := .mono (TypeSystem.Ty.nominal Sol.Std.std.Proxy.id [mapType k v]) }
  have inputs : body.source.inputs = [binder] := rfl
  have req : (⟨0⟩ : RequirementId) = r.requirement := rfl
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [root]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last ret, evalStatement_of_lookup ret,
    evalExpression_of_lookup lit, solcore_eval, evidence, value, req]

local notation "identityImpl" => Sol.Std.std.«impl#Typedef<$0,$0>».id

solcore_data identityRepBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.std.«impl#Typedef<$0,$0>».signature, Sol.Std.std.Typedef.signature,
      Sol.Std.std.«impl#Typedef<$0,$0>».rep.signature, Sol.Std.std.«impl#Typedef<$0,$0>».rep.definition⟩
    [(⟨identityImpl, 0⟩, t)]

/-- The identity implementation returns even non-word values unchanged. -/
theorem identityRep_law {p : Program} (_ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (identityRepBody p t)) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (identityRepBody p t) [] [v]) h (.ok v) h.evm := by
  let body := identityRepBody p t
  let root : StatementId := ⟨⟨identityImpl, 0⟩⟩
  let id : ExpressionId := ⟨⟨identityImpl, 1⟩⟩
  let x : TypedBinder := { id := ⟨identityImpl, 0⟩, name := "x", scheme := .mono t }
  have inputs : body.source.inputs = [x] := rfl
  have ret : body.source.lookupStatement? root =
      some ⟨root, Load.emptySpan, _, .returnStmt (some id)⟩ := rfl
  have ref : body.source.lookupExpression? id =
      some { id, span := Load.emptySpan, type := t, form := .reference "x" (.local x.id) } := rfl
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [root]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last ret, evalStatement_of_lookup ret, evalExpression_of_lookup ref, solcore_eval]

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
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext
  let p := Sol.Std.program.extend tail
  let body := storageRepBody p t
  let x : TypedBinder := { id := ⟨repImpl, 0⟩, name := "x", scheme := .mono (TypeSystem.Ty.nominal Sol.Std.std.storage.id [t]) }
  let payload : TypedBinder := { id := ⟨repImpl, 1⟩, name := "w", scheme := .mono .word }
  let stmt (i : Nat) : StatementId := ⟨⟨repImpl, i⟩⟩
  let expr (i : Nat) : ExpressionId := ⟨⟨repImpl, i⟩⟩
  let ctor : DataConstructorInstantiation := ⟨⟨Sol.Std.std.storage.id, 0⟩,
    [(⟨Sol.Std.std.storage.id, 0⟩, t)], [.word], x.scheme.body⟩
  let arm : TypedMatchCase :=
    { span := Load.emptySpan
      pattern := ⟨.constructor Load.emptySpan none [] "storage" 1, x.scheme.body, .constructor ctor [.binder payload], []⟩
      body := [stmt 2] }
  let m : MatchResolution := ⟨expr 1, ⟨repImpl, 2⟩, [arm], none, [], []⟩
  have root : body.source.lookupStatement? (stmt 0) = some ⟨stmt 0, Load.emptySpan, _, .matchWith m⟩ := rfl
  have ret : body.source.lookupStatement? (stmt 2) = some ⟨stmt 2, Load.emptySpan, _, .returnStmt (some (expr 3))⟩ := rfl
  have lhs : body.source.lookupExpression? (expr 1) =
      some { id := expr 1, span := Load.emptySpan, type := x.scheme.body, form := .reference "x" (.local x.id) } := rfl
  have rhs : body.source.lookupExpression? (expr 3) =
      some { id := expr 3, span := Load.emptySpan, type := .word, form := .reference "w" (.local payload.id) } := rfl
  let ctx := inputContext body
  have arity : rootArity? ctx arm.pattern.source arm.pattern.resolution = some 1 := rfl
  have matched : selectCase? ctx (storedAt t w) m.cases m.defaultBody =
      some (.arm [stmt 2] [(payload, .word w)]) := by
    change (selectCase? ctx (storedAt t w) [arm] none) = _
    simp only [selectCase?, matchPattern?, arity]
    simp [arm, ctor, matchPatternResolutionInstructions,
      matchValues, matchHead, instantiationsAgree, storageRef, x, TypeSystem.Scheme.mono]
  have bind : extendBinders? body.source.owner ctx [payload] =
      some (ctx.withLocal payload.id payload.scheme payload.schemeRequirements) := rfl
  have inputs : body.source.inputs = [x] := rfl
  have scrutinee : m.scrutinee = expr 1 := rfl
  change extendBinders? body.source.owner body.context body.source.inputs = some ctx at valid
  apply callOutcome_of_append
  rw [invokeBody_of_facts (bodyInstance := body) (by rfl) (roots := [stmt 0]) (by rfl) valid]
  simp [inputs, evalFunctionStatements_last root, evalStatement_of_lookup root,
    evalStatementForm_match (resolution := m) lhs, evalExpression_of_lookup lhs, scrutinee, matched, bind,
    evalStatement_of_lookup ret, evalExpression_of_lookup rhs, solcore_eval]

end Solcore.Prove.StdLaws
