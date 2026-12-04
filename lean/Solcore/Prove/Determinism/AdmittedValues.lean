import Solcore.Prove.Determinism.Entry

/-! Values produced by the pure rules, and values extracted from a scrutinee. -/
namespace Solcore.Prove.Determinism

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic

variable [policy : FormAdmission]

theorem _root_.Solcore.SourceSemantics.Dynamic.StringPrim.Applies.valueOK
    (applies : Dynamic.StringPrim.Applies op vs h v k) : valueOK v := by
  rcases applies.result_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem values_cons {v vs} : valuesOK (v :: vs) ↔ valueOK v ∧ valuesOK vs :=
  Bool.and_eq_true_iff

theorem packed_values (h : ValuesPack vs v) : valuesOK vs ↔ valueOK v := by
  induction h with
  | nil => exact Iff.rfl
  | singleton => simp [valuesOK]
  | cons _ ih => exact (values_cons.trans (and_congr_right fun _ => ih)).trans Bool.and_eq_true_iff.symm

theorem value_at (h : ValueAt vs i v) (good : valuesOK vs) : valueOK v := by
  induction h with
  | head => exact (values_cons.mp good).1
  | tail _ ih => exact ih (values_cons.mp good).2

theorem values_replace (h : ValuesReplaceAt vs i v out) (xs : valuesOK vs) (good : valueOK v) : valuesOK out := by
  induction h with
  | head => exact values_cons.mpr ⟨good, (values_cons.mp xs).2⟩
  | tail _ ih => exact values_cons.mpr ⟨(values_cons.mp xs).1, ih (values_cons.mp xs).2 good⟩

theorem default_value (h : DefaultValue ty v) : valueOK v := by
  induction h with
  | product _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih, jh⟩
  | comptime _ ih => exact ih
  | _ => rfl

theorem lookup_value (h : MappingLookup key entries v) (good : entriesOK entries) : valueOK v := by
  induction h with
  | head => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp good).2

private theorem mapping_update (h : MappingUpdate k v xs ys) (keys : valueOK k) (newVal : valueOK v)
    (good : entriesOK xs) : entriesOK ys := by
  induction h with
  | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keys, newVal⟩, (Bool.and_eq_true_iff.mp good).2⟩
  | tail _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp good).1, ih (Bool.and_eq_true_iff.mp good).2⟩

theorem mapping_insert (h : MappingInsert k v xs ys) (key : valueOK k) (val : valueOK v)
    (good : entriesOK xs) : entriesOK ys := by
  cases h with
  | update h => exact mapping_update h key val good
  | append =>
    apply entriesOK_iff.mpr
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact entriesOK_iff.mp good e old
    · cases List.mem_singleton.mp new; exact ⟨key, val⟩

theorem primitive_binary_value (h : BinaryPrimitiveApplies op l r v) : valueOK v := by cases h <;> rfl

theorem fixed_binary_value (h : FixedBinaryApplies ty op l r v) : valueOK v := by cases h <;> rfl

theorem binary_value (h : BinaryValueApplies ty op l r v) : valueOK v := by
  cases h with
  | primitive _ a => exact primitive_binary_value a
  | fixed _ a => exact fixed_binary_value a

theorem unary_value (h : UnaryValueApplies ty op x v) : valueOK v := by cases h <;> rename_i a <;> cases a <;> rfl

theorem builtin_value (h : BuiltinApplies op xs v) : valueOK v := by
  cases h with
  | wordOpcode a => obtain ⟨_, _, _, _, _, rfl⟩ := wordOpcodeValue_inv a; rfl
  | _ => rfl

theorem coercion_value (h : CoercionApplies c edge v w) (good : valueOK v) : valueOK w := by
  cases h with | intro _ op => cases op <;> first | rfl | exact good

theorem assignment_value (h : CompoundAssignmentApplies ty op old rhs v) (good : valueOK rhs) : valueOK v := by
  cases h with
  | primitive _ a =>
    cases a <;> first | exact good | exact primitive_binary_value (by assumption)
  | _ => apply fixed_binary_value <;> assumption

theorem bitNot_value (h : BitNotAssignmentApplies ty old v) : valueOK v := by
  cases h <;> rename_i a <;> cases a <;> rfl

mutual
  theorem pattern_value (h : PatternInstructionMatches c v code bindings rest) (good : valueOK v) :
      valuesOK (bindings.map Prod.snd) :=
    match h with
    | .wildcard | .integerLiteral _ | .boolLiteral => rfl
    | .binder => values_cons.mpr ⟨good, rfl⟩
    | .constructor _ _ children => pattern_values children good
    | .tuple pack _ children => pattern_values children ((packed_values pack).mpr good)
    | .uint256Word children => pattern_values children rfl
  termination_by structural h

  theorem pattern_values (h : PatternInstructionsMatch c vs code bindings rest) (good : valuesOK vs) :
      valuesOK (bindings.map Prod.snd) :=
    match h with
    | .nil => rfl
    | .cons head tail => by
      have l := pattern_value head (values_cons.mp good).1
      have r := pattern_values tail (values_cons.mp good).2
      apply valuesOK_iff.mpr
      rw [List.map_append]
      intro v mem
      exact (List.mem_append.mp mem).elim (valuesOK_iff.mp l v) (valuesOK_iff.mp r v)
  termination_by structural h
end

theorem selected_values (h : MatchCasesSelect c v arms fallback selection) (good : valueOK v) :
    ∀ {body bs}, selection = .arm body bs → valuesOK (bs.map Prod.snd) := by
  induction h with
  | head matched =>
    rintro _ _ eq
    cases eq
    cases matched with | intro _ m => exact pattern_value m good
  | tail _ _ ih => exact ih
  | default | noBranch => intro _ _ eq; cases eq

end Solcore.Prove.Determinism
