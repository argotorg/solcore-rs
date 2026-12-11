import StdProofs.EntryWire
import StdProofs.EntryFallback

/-! The ordered selector dispatch and an entry certificate (ported from solcore-lean's
`Std/Laws/EntryDispatch.lean`; unchanged against the head std). -/

namespace Solcore.Prove.StdLaws.Entry
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

/-- An outcome at any caller heap with this EVM state. Private cells can be appended. -/
abbrev Runs (a : EvalM Value) (s : Evm.State) (out : Except Stop Value) (t : Evm.State) :=
  ∀ cells : List Cell, CallOutcome a ⟨cells, s⟩ out t

abbrev Halts (a : EvalM Value) (s : Evm.State) (why : SemanticFault) (t : Evm.State) :=
  Runs a s (.error (.fault why)) t

theorem witnessed {p b d args s why t} (law : Halts (invokeBody p b d args) s why t) (cells : List Cell) :
    ∃ after, BodyFaults p b d ⟨cells, s⟩ args why after ∧ after.evm = t := by
  exact ⟨_, invokeBody_faults (EvalM.faults_iff_outcome.mpr (law cells)), rfl⟩

theorem fallback_callback_returns {p : Program} (ext : Sol.Std.program.Extends p) (fn : GlobalFunction)
    (s t : Evm.State) (k : Runs (applyFunction p fn.instantiation fn.evidence []) s (.ok .unit) t) :
    Runs (invokeBody p (InvokeFallback.body p) [] [.global fn, .unit]) s (.ok .unit) t := by
  intro cells
  solcore_run InvokeFallback

theorem fallback_callback_halts {p : Program} (ext : Sol.Std.program.Extends p) (fn : GlobalFunction)
    (s t : Evm.State) (why : SemanticFault) (k : Halts (applyFunction p fn.instantiation fn.evidence []) s why t) :
    Halts (invokeBody p (InvokeFallback.body p) [] [.global fn, .unit]) s why t := by
  intro cells
  solcore_run InvokeFallback

structure Arm where
  method : Load.ContractMethod
  wire : Evm.Bytes
  selector : Word
  callback : GlobalFunction
  /-- The compiler's adapter for this method when the descriptor's callback is the adapter, the
  constant of the SAIL function `<contract>.$solcore$dispatch$adapter$<method>`. -/
  adapter : Option Solcore.Resolved.DeclarationId
  descriptor : Value
  exec : Program → BodyInstance
  dictionary : EvidenceEnvironment

def Arm.call (row : Arm) (p : Program) : EvalM Value :=
  invokeBody p (row.exec p) row.dictionary [row.descriptor]

/-- The ABI row, the signature hash and the callback carried by its typed descriptor agree. -/
structure Arm.Valid (r : Arm) : Prop where
  width : r.wire.length = 4
  spelling : ContractRuntime.encodeBytesText r.wire.toByteArray = r.method.selector
  word : selectorWord r.wire = r.selector
  signature : (Evm.hashBytes r.method.signature.toUTF8.data.toList).shiftRight (Word.ofNatModulo 224) = r.selector
  /-- The callback is the method itself, or the compiler's adapter for this method: the command
  sets `adapter` only to the constant of the function named `<contract>.$solcore$dispatch$adapter$<method>`
  and fails otherwise. That the adapter's body unpacks the arguments and calls the method is not
  proved here: a theorem about a call that reaches the method through an adapter needs the
  adapter's own law. -/
  function : r.method.function = r.callback.instantiation.declaration ∨
    r.adapter = some r.callback.instantiation.declaration
  descriptor : ∃ inst name pay args rets, r.descriptor = .constructed inst [name, pay, args, rets, .global r.callback]
    ∧ inst.constructor.dataType = Sol.Std.dispatch.Method.id

/-- The ordered dispatch on a full header. -/
def pick (rows : List Arm) (key : Word) : Option Arm :=
  rows.find? (fun row => key == row.selector)

def route (rows : List Arm) (s : Evm.State) : Option Arm :=
  if 4 ≤ s.call.calldata.length then pick rows (selectorWord s.call.calldata) else none

theorem pick_index {early late : List Arm} {row : Arm}
    (distinct : ((early ++ row :: late).map Arm.selector).Nodup) :
    pick (early ++ row :: late) row.selector = some row ∧ row.selector ∉ early.map Arm.selector := by
  induction early with
  | nil => simp [pick]
  | cons head tail ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at distinct
    have different : row.selector ≠ head.selector := by
      intro eq
      apply distinct.1
      exact List.mem_map.mpr ⟨row, List.mem_append_right _ (.head _), eq⟩
    obtain ⟨picked, earlier⟩ := ih distinct.2
    simpa [pick, different, earlier] using picked

abbrev Forwards (inner outer : EvalM Value) (s : Evm.State) :=
  ∀ why t, Halts inner s why t → Halts outer s why t

/-- A full-header miss returns source unit to RunContract; a hit forwards the terminal continuation. -/
def Walk (p : Program) (go : EvalM Value) (rows : List Arm) :=
  ∀ s : Evm.State, 4 ≤ s.call.calldata.length →
    match pick rows (selectorWord s.call.calldata) with
    | some row => Forwards (row.call p) go s
    | none => Runs go s (.ok .unit) s

theorem walk_single {p go row}
    (hit : ∀ s : Evm.State, 4 ≤ s.call.calldata.length → selectorWord s.call.calldata = row.selector →
      Forwards (row.call p) go s)
    (miss : ∀ s : Evm.State, 4 ≤ s.call.calldata.length → selectorWord s.call.calldata ≠ row.selector →
      Runs go s (.ok .unit) s) : Walk p go [row] := by
  intro s full
  by_cases eq : selectorWord s.call.calldata = row.selector
  · simpa [pick, eq] using hit s full eq
  · simpa [pick, eq] using miss s full eq

theorem walk_pair {p go tail rows row} (rest : Walk p tail rows)
    (hit : ∀ s : Evm.State, 4 ≤ s.call.calldata.length → selectorWord s.call.calldata = row.selector →
      Forwards (row.call p) go s)
    (pass : ∀ s : Evm.State, 4 ≤ s.call.calldata.length → selectorWord s.call.calldata ≠ row.selector →
      Forwards tail go s)
    (miss : ∀ s : Evm.State, 4 ≤ s.call.calldata.length → selectorWord s.call.calldata ≠ row.selector →
      Runs tail s (.ok .unit) s → Runs go s (.ok .unit) s) : Walk p go (row :: rows) := by
  intro s full
  by_cases eq : selectorWord s.call.calldata = row.selector
  · simpa [pick, eq] using hit s full eq
  · have skip : pick (row :: rows) (selectorWord s.call.calldata) = pick rows (selectorWord s.call.calldata) := by
      simp [pick, eq]
    rw [skip]
    have next := rest s full
    cases found : pick rows (selectorWord s.call.calldata) with
    | none => rw [found] at next; exact miss s full eq next
    | some arm => rw [found] at next; exact fun why t k => pass s full eq why t (next why t k)

theorem size_ge_four (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus) :
    Word.ofNatModulo 4 ≤ Evm.calldatasize (enter s) ↔ 4 ≤ s.call.calldata.length := by
  change 4 ≤ s.call.calldata.length % Core.wordModulus ↔ _
  rw [Nat.mod_eq_of_lt fits]

/-- A certificate consumer can provide a law of the selected ExecMethod at the entered state. -/
def Routed (p : Program) (root fallback : EvalM Value) (rows : List Arm) :=
  ∀ (s : Evm.State), s.call.calldata.length < Core.wordModulus → ∀ why t,
    Halts ((route rows s).elim fallback (·.call p)) (enter s) why t → Halts root s why t

theorem routed_of_walk {p rows root go fallback} (walk : Walk p go rows)
    (short : ∀ s, ¬ Word.ofNatModulo 4 ≤ Evm.calldatasize (enter s) → ∀ why t,
      Halts fallback (enter s) why t → Halts root s why t)
    (matched : ∀ s, Word.ofNatModulo 4 ≤ Evm.calldatasize (enter s) → ∀ why t,
      Halts go (enter s) why t → Halts root s why t)
    (unmatched : ∀ s, Word.ofNatModulo 4 ≤ Evm.calldatasize (enter s) →
      Runs go (enter s) (.ok .unit) (enter s) → ∀ why t,
      Halts fallback (enter s) why t → Halts root s why t) : Routed p root fallback rows := by
  intro s fits why t k
  by_cases full : 4 ≤ s.call.calldata.length
  · have header := (size_ge_four s fits).2 full
    have run := walk (enter s) full
    change (match pick rows (selectorWord s.call.calldata) with
      | some r => Forwards (r.call p) go (enter s)
      | none => Runs go (enter s) (.ok .unit) (enter s)) at run
    cases sel : pick rows (selectorWord s.call.calldata) with
    | none =>
      rw [sel] at run
      exact unmatched s header run why t (by simpa [route, full, sel] using k)
    | some r =>
      rw [sel] at run
      exact matched s header why t (run why t (by simpa [route, full, sel] using k))
  · exact short s (fun h => full ((size_ge_four s fits).1 h)) why t (by simpa [route, full] using k)

/-- The fallback bypasses the method codecs and invokes the global in its descriptor. -/
structure FallbackArm where
  callback : GlobalFunction
  descriptor : Value
  exec : Program → BodyInstance
  dictionary : EvidenceEnvironment
  descriptor_eq : ∃ inst pay args rets, descriptor = .constructed inst [pay, args, rets, .global callback]
    ∧ inst.constructor.dataType = Sol.Std.dispatch.Fallback.id

def FallbackArm.call (fb : FallbackArm) (p : Program) : EvalM Value :=
  invokeBody p (fb.exec p) fb.dictionary [fb.descriptor]

/-- An entry certificate at the exact typed runtime and all extensions of its loaded program. -/
structure Certificate (base : Program) (contract : Load.ContractInfo) where
  runtime : DeclarationInstantiation
  body : Program → BodyInstance
  rows : List Arm
  fallback : FallbackArm
  runtime_eq : contract.runtime = some runtime.declaration
  instance_eq : ∀ p, base.Extends p → functionInstance? p runtime = some (body p)
  methods_eq : rows.map Arm.method = contract.methods
  valid : ∀ r ∈ rows, r.Valid
  distinct : (rows.map Arm.selector).Nodup
  fallback_eq : (contract.fallback.map (·.function)).getD
    Sol.Std.dispatch.fallback_default_implementation.id = fallback.callback.instantiation.declaration
  fallback_guard : ∀ {p}, base.Extends p → ∀ s : Evm.State,
    if contract.fallback.any (·.payable) = true ∨ Evm.callvalue s = Word.zero then
      ∀ t, Runs (applyFunction p fallback.callback.instantiation fallback.callback.evidence []) s (.ok .unit) t →
        Halts (fallback.call p) s (.halted .stop) t
    else
      Halts (fallback.call p) s (.halted (.revert [0xb5, 0x98, 0x8e, 0xa3])) (selectorState nonpayableSelector s)
  routed : ∀ {p}, base.Extends p → Routed p (invokeBody p (body p) [] []) (fallback.call p) rows

theorem Certificate.hit {base contract} (cert : Certificate base contract) {p} (ext : base.Extends p)
    {early late row} (position : cert.rows = early ++ row :: late) {s : Evm.State}
    (fits : s.call.calldata.length < Core.wordModulus) (header : s.call.calldata.take 4 = row.wire) :
    (∀ before ∈ early, s.call.calldata.take 4 ≠ before.wire) ∧
    (∀ why t, Halts (row.call p) (enter s) why t → Halts (invokeBody p (cert.body p) [] []) s why t) := by
  have member : row ∈ cert.rows := position ▸ List.mem_append_right _ (.head _)
  have v := cert.valid row member
  have full : 4 ≤ s.call.calldata.length := by
    have := congrArg List.length header
    rw [List.length_take, v.width] at this
    omega
  have key := ((selectorWord_eq_iff _ _ full v.width).2 header).trans v.word
  have distinct := cert.distinct
  rw [position] at distinct
  have ⟨chosen, noEarlier⟩ := pick_index distinct
  constructor
  · intro before earlier same
    have valid := cert.valid before (position ▸ List.mem_append_left _ earlier)
    have sameKey := ((selectorWord_eq_iff _ _ full valid.width).2 same).trans valid.word
    exact noEarlier (List.mem_map.mpr ⟨before, earlier, sameKey.symm.trans key⟩)
  · intro why t k
    apply cert.routed ext s fits
    simpa [route, full, key, position, chosen] using k

def Misses (rows : List Arm) (s : Evm.State) : Prop :=
  s.call.calldata.length < 4 ∨ ∀ r ∈ rows, s.call.calldata.take 4 ≠ r.wire

theorem Certificate.route_miss {base contract} (cert : Certificate base contract) {s}
    (unmatched : Misses cert.rows s) : route cert.rows s = none := by
  by_cases full : 4 ≤ s.call.calldata.length
  · rw [route, if_pos full, pick, List.find?_eq_none]
    intro r mem
    have v := cert.valid r mem
    have different := unmatched.resolve_left (by omega) r mem
    have neq : selectorWord s.call.calldata ≠ r.selector := fun eq =>
      different ((selectorWord_eq_iff _ _ full v.width).1 (eq.trans v.word.symm))
    simp [neq]
  · simp [route, full]

theorem Certificate.miss {base contract} (cert : Certificate base contract) {p} (ext : base.Extends p)
    {s : Evm.State} (fits : s.call.calldata.length < Core.wordModulus) (unmatched : Misses cert.rows s) :
    ∀ why t, Halts (cert.fallback.call p) (enter s) why t → Halts (invokeBody p (cert.body p) [] []) s why t := by
  intro why t k
  apply cert.routed ext s fits
  simpa [cert.route_miss unmatched] using k

end Solcore.Prove.StdLaws.Entry
