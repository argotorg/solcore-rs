import Solcore.SourceSemantics.Dynamic.Selection

/-! Positional properties of the dictionary, including shadowed entries. -/
namespace Solcore.SourceSemantics.Dynamic
open Frontend Frontend.SourceInference TypeSystem

namespace MethodDictionary

private theorem mapM_each {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases first : f x <;> cases rest : xs.mapM f <;> simp_all
    subst ys
    exact .cons first ih

private theorem mapM_sources {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (pairs : Forall₂ (fun x y => f x = some y) xs ys) {y} (mem : y ∈ ys) :
    ∃ x, f x = some y := by
  induction pairs with
  | nil => cases mem
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,head⟩
    · exact ih tail

private theorem own_keys {gs : List ProgramPredicate} {a b d : EvidenceEnvironment}
    (ok : declared? gs a b = some d) : d.map Prod.fst = gs := by
  have pairs := mapM_each ok
  clear ok
  induction pairs with
  | nil => rfl
  | @cons goal entry _ _ row _ ih =>
    rw [List.map_cons, ih, of_decide_eq_true (List.find?_some (p := fun e : ProgramPredicate × TraitEvidence => decide (e.1 = goal)) row)]

private theorem own_mem {gs : List ProgramPredicate} {a b d : EvidenceEnvironment}
    (ok : declared? gs a b = some d) (mem : row ∈ d) : row ∈ a ++ b := by
  obtain ⟨_, found⟩ := mapM_sources (mapM_each ok) mem
  exact List.mem_of_find?_eq_some found

private theorem guard_goal {a : Option (List TraitEvidence)} {goals : List ProgramPredicate}
    (ok : (do let ts ← a
              guard (ts.map TraitEvidence.goal = goals)
              return ts) = some trees) : a = some trees ∧ trees.map TraitEvidence.goal = goals := by
  cases a with
  | none => cases ok
  | some ts =>
    by_cases h : ts.map TraitEvidence.goal = goals <;> simp_all [guard, failure]

theorem headers_keys (ok : headers? r rules goals ps = some trees) :
    trees.map TraitEvidence.goal = goals := (guard_goal (a := headerSource? r rules _ _) (by exact ok)).2

/-- Appending catalog rules preserves a producer's successful designation. The
native resolver still runs on the original snapshot. -/
theorem headers_extend {before after : List ProgramImplRule} (extendsRules : before <+: after)
    (ok : headers? recipe before goals ps = some trees) : headers? recipe after goals ps = some trees := by
  cases recipe with
  | primarySuffix => exact ok
  | native pinned =>
    by_cases h : pinned <+: before
    · simpa only [headers?, headerSource?, guard, h, h.trans extendsRules, ite_true] using ok
    · simp [headers?, headerSource?, guard, h, failure] at ok

mutual
private theorem weaken {small large : List ProgramImplRule} (incl : small ⊆ large)
    (v : EvidenceValid ass small g t) : EvidenceValid ass large g t := by
  cases v with
  | assumption mem => exact .assumption mem
  | implementation mem id head valid => exact .implementation (incl mem) id head (weakenList incl valid)
private theorem weakenList {small large : List ProgramImplRule} (incl : small ⊆ large)
    (v : Forall₂ (EvidenceValid ass small) gs ts) : Forall₂ (EvidenceValid ass large) gs ts := by
  cases v with
  | nil => exact .nil
  | cons h t => exact .cons (weaken incl h) (weakenList incl t)
end

theorem nativeHeader_of_resolved {rules : List ProgramImplRule} {goal : ProgramPredicate}
    {raw : TypedTraitResolution.Evidence}
    (result : (TypedTraitResolution.resolve rules 32 goal).outcome = .success raw) :
    nativeHeader? rules goal = some (MethodEvidence.evidence raw) := by
  obtain ⟨_, rep, valid⟩ := TraitResolutionSoundness.resolve_success_evidenceValid result
  rw [rep.functional (MethodEvidence.evidence_represents _)] at valid
  cases raw with
  | byAssumption g => simp only [MethodEvidence.evidence] at valid; cases valid with | assumption mem => cases mem
  | byImpl g i ps =>
    have eq : g = goal := by simpa only [MethodEvidence.evidence, TraitEvidence.goal] using valid.evidence_goal_eq
    simp [nativeHeader?, result, eq, guard]

private theorem native_valid (ok : nativeHeader? rules g = some t) : EvidenceValid [] rules t.goal t := by
  unfold nativeHeader? at ok
  split at ok <;> try contradiction
  rename_i raw result
  obtain ⟨_, rep, valid⟩ := TraitResolutionSoundness.resolve_success_evidenceValid result
  have tree := Option.some.inj ((nativeHeader_of_resolved result).symm.trans (by simpa [nativeHeader?, result] using ok))
  rw [← tree, ← rep.functional (MethodEvidence.evidence_represents _), valid.evidence_goal_eq]
  exact valid

theorem headers_valid (ok : headers? r rules gs ps = some trees)
    (childrenValid : ∀ t ∈ ps, EvidenceValid [] rules t.goal t) :
    ∀ t ∈ trees, EvidenceValid [] rules t.goal t := by
  have first := (guard_goal (a := headerSource? r rules _ _) (by exact ok)).1
  intro t mem
  cases r with
  | primarySuffix =>
    cases first
    exact childrenValid _ (List.mem_of_mem_drop mem)
  | native pinned =>
    change (guard (pinned <+: rules) >>= fun _ => gs.mapM (nativeHeader? pinned)) = some trees at first
    by_cases sub : pinned <+: rules
    · simp only [guard, sub, ite_true, pure] at first
      obtain ⟨_, selected⟩ := mapM_sources (mapM_each first) mem
      exact weaken sub.subset (native_valid selected)
    · simp [guard, sub, failure] at first

/-- Successful projection exposes its three blocks and the exact header operation. -/
theorem method_parts {tr : ProgramTraitSignature} {i : ProgramImplementationSignature}
    {m : ProgramImplMethodSignature} (ok : method? rules r tr i m sub ps dispatch = some d) :
    ∃ hs own, headers? r rules (headerGoals tr i sub) ps = some hs ∧
      ps.map TraitEvidence.goal = i.wherePredicates.map (ProgramPredicate.applyParameters sub) ∧
      declared? (m.wherePredicates.map (ProgramPredicate.applyParameters sub)) dispatch (rows ps) = some own ∧
      d = rows hs ++ rows ps ++ own := by
  unfold method? at ok
  cases h : headers? r rules (headerGoals tr i sub) ps with
  | none => simp [h] at ok
  | some hs =>
    by_cases e : ps.map TraitEvidence.goal = i.wherePredicates.map (ProgramPredicate.applyParameters sub)
    · cases o : declared? (m.wherePredicates.map (ProgramPredicate.applyParameters sub)) dispatch (rows ps) with
      | none => simp [h, e, o, guard] at ok
      | some own => exact ⟨hs, own, rfl, e, rfl, by simpa [h, e, o, guard] using ok.symm⟩
    · simp [h, e, guard, failure] at ok

@[simp] theorem rows_keys (ts : List TraitEvidence) : (rows ts).map Prod.fst = ts.map TraitEvidence.goal := by
  simp [rows, Function.comp_def]

theorem Designated.keys (des : Designated p defn tr i m sub full t dispatch callee) :
    callee.map Prod.fst = (methodAssumptions tr i m).map (ProgramPredicate.applyParameters full) := by
  obtain ⟨hs, own, h, e, o, rfl⟩ := method_parts des.dictionary
  simp only [List.map_append, rows_keys, headers_keys h, e, own_keys o, methodAssumptions,
    ProgramImplementationSignature.methodAssumptions, headerGoals]

private theorem children_valid (valid : EvidenceValid [] rules g t) :
    ∀ x ∈ children t, EvidenceValid [] rules x.goal x := by
  cases valid with
  | assumption mem => cases mem
  | implementation _ _ _ spine =>
    simp only [children]
    have each {goals : List ProgramPredicate} {trees : List TraitEvidence}
        (h : Forall₂ (EvidenceValid [] rules) goals trees) : ∀ x ∈ trees, EvidenceValid [] rules x.goal x := by
      induction h with
      | nil => simp
      | cons first _ ih =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact first.evidence_goal_eq ▸ first
        · exact ih x tail
    exact each spine

theorem dispatch_valid (req : RequirementsProduceEnvironment c caller ids gs d) :
    ∀ row ∈ d, EvidenceValid [] c.signatures.resolutionRules row.1 row.2 := by
  induction req with
  | nil => simp
  | cons h _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h.closed_valid
    · exact ih row tail

private theorem rows_each {ts : List TraitEvidence} {P : ProgramPredicate → TraitEvidence → Prop}
    (tsValid : ∀ t ∈ ts, P t.goal t) : ∀ row ∈ rows ts, P row.1 row.2 := by
  intro row mem
  obtain ⟨t, member, rfl⟩ := List.mem_map.mp mem
  exact tsValid t member

theorem Designated.pointwise (des : Designated p defn tr i m sub full t dispatch callee)
    (primary : EvidenceValid [] p.signatures.resolutionRules g t)
    (dispatched : ∀ row ∈ dispatch, EvidenceValid [] p.signatures.resolutionRules row.1 row.2) :
    ∀ row ∈ callee, EvidenceValid [] p.signatures.resolutionRules row.1 row.2 := by
  obtain ⟨hs, own, h, _, o, rfl⟩ := method_parts des.dictionary
  have impl := rows_each (children_valid primary)
  have header := rows_each (headers_valid h (children_valid primary))
  intro row mem
  rcases List.mem_append.mp mem with front | member
  · exact (List.mem_append.mp front).elim (header row) (impl row)
  · exact (List.mem_append.mp (own_mem o member)).elim (dispatched row) (impl row)

private theorem assemble_of_entries {d : EvidenceEnvironment} (keys : d.map Prod.fst = gs)
    (each : ∀ row ∈ d, EvidenceEntryOriginates caller roots row.1 row.2) :
    EvidenceEnvironment.AssembledFrom caller roots gs d := by
  subst gs
  induction d with
  | nil => exact .nil
  | cons r _ ih => exact .cons (each r (.head _)) (ih fun e h => each e (.tail _ h))

/-- The independent native header may introduce a root. Every further entry comes
from the actual primary or one of the dispatched requirements. -/
theorem Designated.assembly (des : Designated p defn tr i m sub full t dispatch callee)
    (source : ∀ row ∈ dispatch, row.2.goal = row.1) :
    ∃ hs, headers? defn.headerRecipe p.signatures.resolutionRules (headerGoals tr i full) (children t) = some hs ∧
      EvidenceEnvironment.AssembledFrom caller ((t :: dispatch.map Prod.snd) ++ hs)
        ((methodAssumptions tr i m).map (ProgramPredicate.applyParameters full)) callee := by
  obtain ⟨hs, own, h, _, projection, shape⟩ := method_parts des.dictionary
  refine ⟨hs, h, assemble_of_entries des.keys ?_⟩
  let roots := (t :: dispatch.map Prod.snd) ++ hs
  have header : ∀ x ∈ hs, EvidenceEntryOriginates caller roots x.goal x := fun x mem =>
    .root (List.mem_append_right _ mem) (.self x) rfl
  have impl : ∀ x ∈ children t, EvidenceEntryOriginates caller roots x.goal x := by
    intro x mem
    refine .root (root := t) (List.mem_append_left _ (.head _)) ?_ rfl
    cases t with
    | assumption _ => cases mem
    | implementation _ _ _ => exact .premise mem (.self _)
  have dispatchRows : ∀ e ∈ dispatch, EvidenceEntryOriginates caller roots e.1 e.2 := fun e mem =>
    .root (List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨e, mem, rfl⟩))) (.self _) (source e mem)
  rw [shape]
  intro e mem
  rcases List.mem_append.mp mem with front | last
  · exact (List.mem_append.mp front).elim (rows_each header e) (rows_each impl e)
  · exact (List.mem_append.mp (own_mem projection last)).elim (dispatchRows e) (rows_each impl e)

theorem IntegerDesignated.parts (des : IntegerDesignated i m sub t callee) :
    ∃ own, declared? (m.wherePredicates.map (ProgramPredicate.applyParameters sub)) [] (rows (children t)) = some own ∧
      callee = rows (children t) ++ own := by
  have ok := des.dictionary
  unfold integer? at ok
  cases o : declared? (m.wherePredicates.map (ProgramPredicate.applyParameters sub)) [] (rows (children t)) with
  | none => simp [o] at ok
  | some own => exact ⟨own, rfl, by simpa [o] using ok.symm⟩

theorem IntegerDesignated.keys (des : IntegerDesignated i m sub t callee) :
    callee.map Prod.fst = (i.wherePredicates ++ m.wherePredicates).map (ProgramPredicate.applyParameters sub) := by
  obtain ⟨own, o, rfl⟩ := des.parts
  simp only [List.map_append, rows_keys, own_keys o, des.where_goals]

theorem IntegerDesignated.pointwise (des : IntegerDesignated i m sub t callee)
    (primary : EvidenceValid [] rules g t) : ∀ row ∈ callee, EvidenceValid [] rules row.1 row.2 := by
  obtain ⟨own, o, rfl⟩ := des.parts
  have impl := rows_each (children_valid primary)
  intro row mem
  rcases List.mem_append.mp mem with inside | projected
  · exact impl _ inside
  · exact impl _ (by simpa using own_mem o projected)

end MethodDictionary

namespace MethodSelected

theorem primary (h : MethodSelected p c caller tr name tys ids b d) :
    ∃ id rest g t defn, ids = id :: rest ∧ RequirementSelectsMethod p c caller id g name defn t := by
  cases h with | intro selected => exact ⟨_, _, _, _, _, rfl, selected⟩

theorem body (h : MethodSelected p c caller tr name tys ids b d) :
    ∃ i m trait defn sub, TraitMethodInstantiates p i m trait defn (methodInstantiation sub m tys) b := by
  cases h; exact ⟨_, _, _, _, _, by assumption⟩

theorem covers (h : MethodSelected p c caller tr name tys ids b d) : d.Covers b.context := by cases h; assumption

theorem keys (h : MethodSelected p c caller tr name tys ids b d) : d.map Prod.fst = b.context.assumptions := by
  cases h with | intro _ _ _ _ _ _ _ _ _ _ _ inst des _ =>
    cases inst with | intro _ _ _ _ _ _ _ _ _ _ _ ctx => rw [ctx]; exact des.keys

theorem pointwise (h : MethodSelected p c caller tr name tys ids b d) (sig : c.signatures = p.signatures) :
    ∀ row ∈ d, EvidenceValid [] p.signatures.resolutionRules row.1 row.2 := by
  cases h with | intro sel _ _ _ _ _ _ _ _ _ req _ des _ =>
    cases sel with | intro produced _ =>
      apply des.pointwise (by simpa only [sig] using produced.closed_valid)
      simpa only [sig] using MethodDictionary.dispatch_valid req

end MethodSelected

namespace FromIntegerMethodSelected

theorem primary (h : FromIntegerMethodSelected p c caller rid ty b d) :
    ∃ t defn, RequirementSelectsMethod p c caller rid (ProgramSignatures.builtinIntPredicate ty) "fromInteger" defn t := by
  cases h with | intro selected => exact ⟨_, _, selected⟩

theorem body (h : FromIntegerMethodSelected p c caller rid ty b d) :
    ∃ defn ∈ p.methods, ∃ sub, b.source = StructuralSubstitution.applyTypedSource sub defn.body.source ∧
      b.resultType = sub.apply defn.body.resultType := by
  cases h; exact ⟨_, by assumption, _, by assumption, by assumption⟩

theorem covers (h : FromIntegerMethodSelected p c caller rid ty b d) : d.Covers b.context := by cases h; assumption

theorem keys (h : FromIntegerMethodSelected p c caller rid ty b d) : d.map Prod.fst = b.context.assumptions := by
  cases h with | intro _ _ _ _ _ _ _ _ _ _ _ _ ctx des _ => rw [ctx]; exact des.keys

theorem pointwise (h : FromIntegerMethodSelected p c caller rid ty b d) :
    ∀ row ∈ d, EvidenceValid [] c.signatures.resolutionRules row.1 row.2 := by
  cases h with | intro sel _ _ _ _ _ _ _ _ _ _ _ _ des _ =>
    cases sel with | intro produced _ => exact des.pointwise produced.closed_valid

end FromIntegerMethodSelected
end Solcore.SourceSemantics.Dynamic
