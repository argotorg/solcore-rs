import Solcore.Evm.Objects

/-!
# Laws of the object builtins

No opcode of `Opcode.run` reads the object view or changes it (`Opcode.run_withView`). Under a
view that `ObjectView.check` accepts, each labelled builtin's rule is one equation
(`Opcode.runSymbol_datasize` and the others), and what `setimmutable` stores while creating is
what `loadimmutable` reads in the installed code (`loadimmutable_after_setimmutable`).
-/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)

/-- The state with its object view replaced. -/
def State.withView (s : State) (v : Option ObjectView) : State := { s with objectView? := v }

/-- The result with the object view of its state replaced. -/
def Result.withView : Result → Option ObjectView → Result
  | .next w s, v => .next w (s.withView v)
  | .halt h s, v => .halt h (s.withView v)
  | .refused op why, _ => .refused op why

theorem withMemory_withView {offset size : Nat} {s : State} {v : Option ObjectView}
    {k k' : State → Result} (hk : ∀ t, k' (t.withView v) = (k t).withView v) :
    withMemory offset size (s.withView v) k' = (withMemory offset size s k).withView v := by
  unfold withMemory
  split
  · exact hk s
  · split
    · exact hk { s with memorySize := expandedSize s.memorySize (offset + size) }
    · rfl

theorem CallArgs.applyReply_withView (m : CallArgs) (s : State) (v : Option ObjectView)
    (a : Answer) : m.applyReply (s.withView v) a = (m.applyReply s a).withView v := by
  cases a with
  | failure => rfl
  | success d e =>
    unfold CallArgs.applyReply CallArgs.commit
    by_cases h : m.kind = .staticcall
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl

theorem CallArgs.run_withView (m : CallArgs) (s : State) (v : Option ObjectView) :
    m.run (s.withView v) = (m.run s).withView v := by
  unfold CallArgs.run
  split
  · show Result.next _ (m.applyReply (s.withView v) (m.reply (s.withView v))) = _
    rw [applyReply_withView]
    rfl
  · rfl

theorem CreateArgs.complete_withView (s : State) (q : CreateQuestion) (a : Answer)
    (v : Option ObjectView) :
    CreateArgs.complete (s.withView v) q a = (CreateArgs.complete s q a).withView v := by
  cases a with
  | failure => rfl
  | success code e =>
    by_cases valid : validCode code = true
    · simp only [CreateArgs.complete, valid, ite_true]; rfl
    · simp only [CreateArgs.complete, valid]; rfl

theorem CreateArgs.request?_withView (m : CreateArgs) (s c : State) (v w : Option ObjectView) :
    m.request? (s.withView v) (c.withView w) = m.request? s c := by
  unfold CreateArgs.request? CreateArgs.target CreateArgs.input CreateArgs.question State.world
    State.self
  rfl

theorem CreateArgs.run_withView (m : CreateArgs) (s : State) (v : Option ObjectView) :
    m.run (s.withView v) = (m.run s).withView v := by
  unfold CreateArgs.run
  split
  · rfl
  · apply withMemory_withView
    intro t
    have same : m.blocked (t.withView v) = m.blocked t := rfl
    have request : m.request? (t.withView v) (CreateArgs.bump (t.withView v)) =
        m.request? t (CreateArgs.bump t) :=
      CreateArgs.request?_withView m t (CreateArgs.bump t) v v
    unfold CreateArgs.attempt CreateArgs.entry
    rw [same, request]
    by_cases blocked : m.blocked t = true
    · simp only [blocked, ite_true]; rfl
    · simp only [blocked]
      cases m.request? t (CreateArgs.bump t) with
      | none => rfl
      | some q => exact complete_withView (CreateArgs.bump t) q _ v

theorem selfdestruct_withView (a : Word) (s : State) (v : Option ObjectView) :
    selfdestruct a (s.withView v) = (selfdestruct a s).withView v := by
  unfold selfdestruct
  have same : (s.withView v).accounts.destroy? (s.withView v).self (address160 a) =
      s.accounts.destroy? s.self (address160 a) := rfl
  dsimp only
  rw [same]
  cases s.accounts.destroy? s.self (address160 a) <;> rfl

theorem returndatacopy_withView (d i n : Word) (s : State) (v : Option ObjectView) :
    returndatacopy d i n (s.withView v) = (returndatacopy d i n s).withView v := by
  unfold returndatacopy
  have same : (s.withView v).returndata = s.returndata := rfl
  rw [same]
  by_cases fits : i.val + n.val ≤ s.returndata.length
  · simp only [fits, ite_true]
    exact withMemory_withView fun _ => by rfl
  · simp only [fits, ite_false]; rfl

theorem mload_withView (a : Word) (s : State) (v : Option ObjectView) :
    mload a (s.withView v) = (mload a s).withView v := by
  unfold mload
  exact withMemory_withView fun _ => by rfl

theorem mstore_withView (a b : Word) (s : State) (v : Option ObjectView) :
    mstore a b (s.withView v) = (mstore a b s).withView v := by
  unfold mstore
  exact withMemory_withView fun _ => by rfl

theorem mstore8_withView (a b : Word) (s : State) (v : Option ObjectView) :
    mstore8 a b (s.withView v) = (mstore8 a b s).withView v := by
  unfold mstore8
  exact withMemory_withView fun _ => by rfl

theorem mcopy_withView (a b c : Word) (s : State) (v : Option ObjectView) :
    mcopy a b c (s.withView v) = (mcopy a b c s).withView v := by
  unfold mcopy
  exact withMemory_withView fun _ => by rfl

theorem calldatacopy_withView (a b c : Word) (s : State) (v : Option ObjectView) :
    calldatacopy a b c (s.withView v) = (calldatacopy a b c s).withView v := by
  unfold calldatacopy
  exact withMemory_withView fun _ => by rfl

theorem codecopy_withView (a b c : Word) (s : State) (v : Option ObjectView) :
    codecopy a b c (s.withView v) = (codecopy a b c s).withView v := by
  unfold codecopy
  exact withMemory_withView fun _ => by rfl

theorem extcodecopy_withView (a b c d : Word) (s : State) (v : Option ObjectView) :
    extcodecopy a b c d (s.withView v) = (extcodecopy a b c d s).withView v := by
  unfold extcodecopy
  exact withMemory_withView fun _ => by rfl

theorem keccak256_withView (a b : Word) (s : State) (v : Option ObjectView) :
    keccak256 a b (s.withView v) = (keccak256 a b s).withView v := by
  unfold keccak256
  exact withMemory_withView fun _ => by rfl

theorem log0_withView (a b : Word) (s : State) (v : Option ObjectView) :
    log0 a b (s.withView v) = (log0 a b s).withView v := by
  unfold log0
  exact withMemory_withView fun _ => by rfl

theorem log1_withView (a b c : Word) (s : State) (v : Option ObjectView) :
    log1 a b c (s.withView v) = (log1 a b c s).withView v := by
  unfold log1
  exact withMemory_withView fun _ => by rfl

theorem log2_withView (a b c d : Word) (s : State) (v : Option ObjectView) :
    log2 a b c d (s.withView v) = (log2 a b c d s).withView v := by
  unfold log2
  exact withMemory_withView fun _ => by rfl

theorem log3_withView (a b c d e : Word) (s : State) (v : Option ObjectView) :
    log3 a b c d e (s.withView v) = (log3 a b c d e s).withView v := by
  unfold log3
  exact withMemory_withView fun _ => by rfl

theorem log4_withView (a b c d e f : Word) (s : State) (v : Option ObjectView) :
    log4 a b c d e f (s.withView v) = (log4 a b c d e f s).withView v := by
  unfold log4
  exact withMemory_withView fun _ => by rfl

theorem return_withView (a b : Word) (s : State) (v : Option ObjectView) :
    «return» a b (s.withView v) = («return» a b s).withView v := by
  unfold «return»
  exact withMemory_withView fun _ => by rfl

theorem revert_withView (a b : Word) (s : State) (v : Option ObjectView) :
    revert a b (s.withView v) = (revert a b s).withView v := by
  unfold revert
  exact withMemory_withView fun _ => by rfl

theorem datacopy_withView (a b c : Word) (s : State) (v : Option ObjectView) :
    datacopy a b c (s.withView v) = (datacopy a b c s).withView v :=
  codecopy_withView a b c s v

/-- No opcode of `Opcode.run` reads the object view, and none changes it. -/
theorem Opcode.run_withView (op : Opcode) (args : List Word) (s : State) (v : Option ObjectView) :
    op.run args (s.withView v) = (op.run args s).withView v := by
  cases op <;>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | rfl
    | exact mload_withView ..
    | exact mstore_withView ..
    | exact mstore8_withView ..
    | exact mcopy_withView ..
    | exact calldatacopy_withView ..
    | exact codecopy_withView ..
    | exact extcodecopy_withView ..
    | exact keccak256_withView ..
    | exact log0_withView ..
    | exact log1_withView ..
    | exact log2_withView ..
    | exact log3_withView ..
    | exact log4_withView ..
    | exact return_withView ..
    | exact revert_withView ..
    | exact datacopy_withView ..
    | exact CallArgs.run_withView ..
    | exact CreateArgs.run_withView ..
    | exact selfdestruct_withView ..
    | exact returndatacopy_withView ..

theorem readBytes_congr {m m' : Nat → Byte} {offset size : Nat}
    (h : ∀ i, i < size → m (offset + i) = m' (offset + i)) :
    readBytes m offset size = readBytes m' offset size := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [readBytes, List.getElem_map, List.getElem_range]
    exact h i (by simpa using hi)

theorem byteSlice_readBytes (m : Nat → Byte) (base n p : Nat) (inside : p + 32 ≤ n) :
    byteSlice (readBytes m base n) p 32 = readBytes m (base + p) 32 := by
  apply List.ext_getElem
  · simp [byteSlice]; omega
  · intro i _ _
    simp [byteSlice, readBytes, Nat.add_assoc]

theorem site_val (base : Word) (q : Nat) (fits : base.val + q < wordModulus) :
    (base + Word.ofNatModulo q).val = base.val + q := by
  rw [Fin.val_add]
  show (base.val + q % wordModulus) % wordModulus = _
  rw [Nat.mod_eq_of_lt (by omega : q < wordModulus), Nat.mod_eq_of_lt fits]

theorem mstore_fits (offset value : Word) (s : State) (fits : offset.val + 32 ≤ wordModulus) :
    mstore offset value s = .next none { s with
      memorySize := expandedSize s.memorySize (offset.val + 32),
      memory := writeWord s.memory offset.val value } := by
  unfold mstore withMemory
  rw [ite_eq_right (by decide), ite_eq_left fits]

namespace ObjectView

/-- The stores of `patch` at sites 32 bytes apart, none past the address space, write the
value at each site and nothing outside them. -/
theorem patch_writes (base value : Word) : ∀ (sites : List Nat) (s : State),
    sites.Pairwise (fun p q => p + 32 ≤ q ∨ q + 32 ≤ p) →
    (∀ q ∈ sites, base.val + q + 32 ≤ wordModulus) →
    ∃ memory size, patch base value sites s =
        .next none { s with memory := memory, memorySize := size } ∧
      (∀ q ∈ sites, readBytes memory (base.val + q) 32 = wordBytes value) ∧
      (∀ i, (∀ q ∈ sites, i < base.val + q ∨ base.val + q + 32 ≤ i) →
        memory i = s.memory i)
  | [], s, _, _ => ⟨s.memory, s.memorySize, rfl, by simp, fun _ _ => rfl⟩
  | q :: qs, s, apart, fits => by
    have hq : base.val + q + 32 ≤ wordModulus := fits q List.mem_cons_self
    have hval := site_val base q (by omega)
    obtain ⟨apartQ, apartRest⟩ := List.pairwise_cons.mp apart
    have step := mstore_fits (base + Word.ofNatModulo q) value s (by rw [hval]; exact hq)
    obtain ⟨memory, size, run, reads, frame⟩ :=
      patch_writes base value qs _ apartRest (fun r hr => fits r (List.mem_cons_of_mem _ hr))
    refine ⟨memory, size, ?_, ?_, ?_⟩
    · simp only [patch, step]
      exact run
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [readBytes_congr fun i hi => frame _ fun r' hr' => by have := apartQ r' hr'; omega]
        show readBytes (writeWord s.memory (base + Word.ofNatModulo r).val value)
          (base.val + r) 32 = _
        rw [hval]
        have written := readBytes_writeBytes s.memory (base.val + r) (wordBytes value)
        rwa [wordBytes_length] at written
      · exact reads r hr
    · intro i outside
      rw [frame i fun r hr => outside r (List.mem_cons_of_mem _ hr)]
      show writeWord s.memory (base + Word.ofNatModulo q).val value i = s.memory i
      have := outside q List.mem_cons_self
      rw [hval]
      unfold writeWord writeBytes
      rw [dite_eq_right (by simp only [wordBytes_length]; omega)]

end ObjectView

theorem Opcode.runSymbol_noView {s : State} (op : Opcode) (label : String) (args : List Word)
    (none : s.objectView? = none) :
    op.runSymbol label args s = .refused op .objectLayoutUnavailable := by
  simp only [Opcode.runSymbol, none]

theorem Opcode.runSymbol_rejected {s : State} {v : ObjectView} {why : String} (op : Opcode)
    (label : String) (args : List Word) (view : s.objectView? = some v)
    (invalid : v.check s.call.code = .error why) :
    op.runSymbol label args s = .refused op (.objectViewRejected why) := by
  simp only [Opcode.runSymbol, view, invalid]

theorem Opcode.runSymbol_datasize {s : State} {v : ObjectView} {label : String}
    {e : CodeImage.Extent} (view : s.objectView? = some v) (valid : v.check s.call.code = .ok ())
    (found : v.resolve label = .ok e) :
    Opcode.datasize.runSymbol label [] s = .next (some (Word.ofNatModulo e.size)) s := by
  simp only [Opcode.runSymbol, view, valid, found]

theorem Opcode.runSymbol_dataoffset {s : State} {v : ObjectView} {label : String}
    {e : CodeImage.Extent} (view : s.objectView? = some v) (valid : v.check s.call.code = .ok ())
    (found : v.resolve label = .ok e) :
    Opcode.dataoffset.runSymbol label [] s = .next (some (Word.ofNatModulo e.offset)) s := by
  simp only [Opcode.runSymbol, view, valid, found]

theorem Opcode.runSymbol_setimmutable {s : State} {v : ObjectView} {key : String}
    {sites : List Nat} {base value : Word} (view : s.objectView? = some v)
    (valid : v.check s.call.code = .ok ()) (table : v.patchSites key = some sites) :
    Opcode.setimmutable.runSymbol key [base, value] s = ObjectView.patch base value sites s := by
  simp only [Opcode.runSymbol, view, valid, table]

theorem Opcode.runSymbol_loadimmutable {s : State} {v : ObjectView} {key : String} {p : Nat}
    (view : s.objectView? = some v) (valid : v.check s.call.code = .ok ())
    (site : v.loadSite key = some p) :
    Opcode.loadimmutable.runSymbol key [] s =
      .next (some (wordOfBytes (byteSlice s.call.code p 32))) s := by
  simp only [Opcode.runSymbol, view, valid, site]

theorem Opcode.runSymbol_linkersymbol {s : State} {v : ObjectView} {name : String} {a : Word}
    (view : s.objectView? = some v) (valid : v.check s.call.code = .ok ())
    (bound : v.libraryAddress name = some a) :
    Opcode.linkersymbol.runSymbol name [] s = .next (some a) s := by
  simp only [Opcode.runSymbol, view, valid, bound]

theorem Opcode.run_datacopy (dst src size : Word) (s : State) :
    Opcode.datacopy.run [dst, src, size] s = Evm.codecopy dst src size s := rfl

/-- What `setimmutable` stores in creation, `loadimmutable` reads at runtime: a creation frame
patches a key's template sites at `base`, and a runtime frame whose code is the `n` bytes
from `base` and whose view reads the key at one of those sites reads the value. -/
theorem loadimmutable_after_setimmutable {s : State} {cv : ObjectView} {key : String}
    {sites : List Nat} {base value : Word}
    (view : s.objectView? = some cv) (valid : cv.check s.call.code = .ok ())
    (table : cv.patchSites key = some sites)
    (apart : sites.Pairwise fun p q => p + 32 ≤ q ∨ q + 32 ≤ p)
    (fits : ∀ q ∈ sites, base.val + q + 32 ≤ wordModulus) :
    ∃ t, Opcode.setimmutable.runSymbol key [base, value] s = .next none t ∧
      ∀ (n p : Nat) (u : State) (rv : ObjectView),
        u.call.code = readBytes t.memory base.val n → u.objectView? = some rv →
        rv.check u.call.code = .ok () → rv.loadSite key = some p → p ∈ sites →
        p + 32 ≤ n →
        Opcode.loadimmutable.runSymbol key [] u = .next (some value) u := by
  obtain ⟨memory, size, run, reads, _⟩ := ObjectView.patch_writes base value sites s apart fits
  refine ⟨_, (Opcode.runSymbol_setimmutable view valid table).trans run, ?_⟩
  intro n p u rv code uview uvalid site mem inside
  rw [Opcode.runSymbol_loadimmutable uview uvalid site, code]
  simp only [byteSlice_readBytes _ _ _ _ inside, reads p mem, wordOfBytes_wordBytes]

end Solcore.Evm
