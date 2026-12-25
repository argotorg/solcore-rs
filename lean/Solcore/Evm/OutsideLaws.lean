import Solcore.Evm.Outside

/-! Bounds on the memory guard and frame laws for child execution. `run_valid` reduces
a call directly to its result word and its parent state `after`. -/

set_option autoImplicit false

namespace Solcore.Evm

open Solcore.Core (Word wordModulus)

theorem memoryguard_eq (size : Word) (s : State)
    (valid : size.val ≤ s.outside.memoryGuard.val ∧ s.outside.memoryGuard.val ≤ size.val + 2 ^ 32) :
    memoryguard size s = s.outside.memoryGuard := ite_eq_left valid

theorem memoryguard_fallback (size : Word) (s : State)
    (invalid : ¬ (size.val ≤ s.outside.memoryGuard.val ∧ s.outside.memoryGuard.val ≤ size.val + 2 ^ 32)) :
    memoryguard size s = size := ite_eq_right invalid

theorem memoryguard_lower (size : Word) (s : State) : size.val ≤ (memoryguard size s).val := by
  simp only [memoryguard]
  split <;> omega

theorem memoryguard_upper (size : Word) (s : State) : (memoryguard size s).val ≤ size.val + 2 ^ 32 := by
  simp only [memoryguard]
  split <;> omega

theorem memoryguard_congr (size : Word) {s t : State} (same : s.outside.memoryGuard = t.outside.memoryGuard) :
    memoryguard size s = memoryguard size t := by
  simp only [memoryguard, same]

theorem Accounts.transfer?_funded (a : Accounts) (src dst v : Word) (nz : v ≠ Word.zero)
    (different : src ≠ dst) (funds : v ≤ (a src).balance)
    (fits : (a dst).balance.val + v.val < wordModulus) :
    a.transfer? src dst v = some (update (update a src { a src with balance := (a src).balance - v })
      dst { a dst with balance := (a dst).balance + v }) := by
  simp [Accounts.transfer?, nz, different, funds, fits]

namespace CallArgs

variable (m : CallArgs) (s : State)

@[simp] theorem run_valid (h : m.extent ≤ wordModulus) :
    m.run s = .next (some (m.reply s).word) (m.after s) := ite_eq_left h

@[simp] theorem run_invalid (h : wordModulus < m.extent) : m.run s = .halt .invalid s :=
  ite_eq_right (by omega)

/-- Extract the result word and every parent projection directly from an observed step. -/
theorem next_iff (v : Option Word) (t : State) : m.run s = .next v t ↔
    m.extent ≤ wordModulus ∧ v = some (m.reply s).word ∧ t = m.after s := by
  by_cases valid : m.extent ≤ wordModulus <;> simp [run, valid, after, eq_comm]

@[simp] theorem reply_asked (h : m.admitted s = true) :
    m.reply s = s.outside.callAt s.outside.cursor (m.question s) := by simp [reply, h]

@[simp] theorem reply_unasked (h : m.admitted s = false) : m.reply s = .failure [] := by simp [reply, h]

theorem underfunded (kind : m.kind = .call ∨ m.kind = .callcode)
    (short : (s.accounts s.self).balance < m.value) : m.admitted s = false := by
  have nz : m.value ≠ Word.zero := fun h => by
    rw [h] at short
    exact Nat.not_lt_zero _ short
  rcases kind with h | h <;> simp [admitted, entryAccounts, h, Accounts.transfer?, short, nz]

@[simp] theorem after_returndata : (m.after s).returndata = (m.reply s).bytes := rfl

@[simp] theorem after_size : (m.after s).memorySize = expandedSize s.memorySize m.extent := rfl

@[simp] theorem after_outside : (m.after s).outside =
    (if m.admitted s then s.outside.advance else s.outside) := rfl

@[simp] theorem after_call : (m.after s).call = s.call := by
  simp only [after, applyReply]
  cases m.reply s <;> by_cases h : m.kind = .staticcall <;> simp [commit, h, Effects.commit]

@[simp] theorem after_block : (m.after s).block = s.block := by
  simp only [after, applyReply]
  cases m.reply s <;> by_cases h : m.kind = .staticcall <;> simp [commit, h, Effects.commit]

theorem run_answer (a : Answer) (valid : m.extent ≤ wordModulus) (ask : m.admitted s = true)
    (answer : s.outside.callAt s.outside.cursor (m.question s) = a) :
    m.run s = .next (some a.word) (m.after s) := by rw [run_valid _ _ valid, reply_asked _ _ ask, answer]

/-- Complete failure state, including returned revert data and the consumed question. -/
theorem after_failure {data : Bytes} (h : m.reply s = .failure data) :
    m.after s = { s with
      returndata := data
      memory := writeBytes s.memory m.outOffset.val (data.take m.outSize.val)
      memorySize := expandedSize s.memorySize m.extent
      outside := if m.admitted s then s.outside.advance else s.outside } := by
  simp [after, applyReply, h, commit]

@[simp] theorem after_output : readBytes (m.after s).memory m.outOffset.val
    (min m.outSize.val (m.reply s).bytes.length) = (m.reply s).bytes.take m.outSize.val := by
  change readBytes (writeBytes _ _ _) _ _ = _
  rw [← List.length_take, readBytes_writeBytes]

/-- The complete output window, including its original suffix after a short reply. -/
theorem after_window :
    let n := min m.outSize.val (m.reply s).bytes.length
    readBytes (m.after s).memory m.outOffset.val m.outSize.val =
      (m.reply s).bytes.take m.outSize.val ++ readBytes s.memory (m.outOffset.val + n) (m.outSize.val - n) := by
  let n := min m.outSize.val (m.reply s).bytes.length
  have splitSize : n + (m.outSize.val - n) = m.outSize.val := Nat.add_sub_of_le (Nat.min_le_left ..)
  have split (mem : Nat → Byte) (o a b : Nat) :
      readBytes mem o (a+b) = readBytes mem o a ++ readBytes mem (o+a) b := by
    simp only [readBytes, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]
  rw [← splitSize, split, splitSize, after_output]
  congr 1
  apply readBytes_writeBytes_disjoint
  right
  simp only [List.length_take, n, Nat.le_refl]

theorem after_memory_outside (i : Nat)
    (h : i < m.outOffset.val ∨ m.outOffset.val + min m.outSize.val (m.reply s).bytes.length ≤ i) :
    (m.after s).memory i = s.memory i := by
  change writeBytes _ _ _ i = _
  simp only [writeBytes, List.length_take, show ¬ (m.outOffset.val ≤ i ∧
    i < m.outOffset.val + min m.outSize.val (m.reply s).bytes.length) by omega, dite_false]

private theorem static_commit (h : m.kind = .staticcall) (a : Answer) : m.commit s a = s := by
  cases a <;> simp [commit, h]

@[simp] theorem static_storage (h : m.kind = .staticcall) : (m.after s).storage = s.storage := by
  simp [after, applyReply, static_commit m s h]

@[simp] theorem static_transient (h : m.kind = .staticcall) : (m.after s).transient = s.transient := by
  simp [after, applyReply, static_commit m s h]

@[simp] theorem static_otherSlots (h : m.kind = .staticcall) : (m.after s).otherSlots = s.otherSlots := by
  simp [after, applyReply, static_commit m s h]

@[simp] theorem static_accounts (h : m.kind = .staticcall) : (m.after s).accounts = s.accounts := by
  simp [after, applyReply, static_commit m s h]

@[simp] theorem static_logs (h : m.kind = .staticcall) : (m.after s).logs = s.logs := by
  simp [after, applyReply, static_commit m s h]

theorem logs_prefix : s.logs <+: (m.after s).logs := by
  change s.logs <+: (m.commit s (m.reply s)).logs
  cases m.reply s with
  | failure => exact ⟨[], by simp [commit]⟩
  | success data e =>
    by_cases h : m.kind = .staticcall
    · exact ⟨[], by simp [commit, h]⟩
    · exact ⟨e.logs, by simp [commit, h, Effects.commit]⟩

theorem mutable_success (a : Bytes) (e : Effects) (ok : m.reply s = .success a e)
    (mutable : m.kind ≠ .staticcall) : m.commit s (m.reply s) =
    e.commit { s with accounts := (m.entryAccounts s).getD s.accounts } := by simp [ok, commit, mutable]

/-- The CALL endowment is already in the entry ledger. Subsequent child
transfers, including transfers back to the caller, execute on that ledger. -/
theorem call_accounts_success (kind : m.kind = .call) {funded : Accounts} {bytes : Bytes} {e : Effects}
    (paid : s.accounts.transfer? s.self (address160 m.target) m.value = some funded)
    (ok : m.reply s = .success bytes e) :
    (m.after s).accounts = e.accounts.foldl AccountEffect.apply funded := by
  simp [after, applyReply, ok, commit, kind, entryAccounts, paid, Effects.commit]

end CallArgs

namespace CreateArgs

def prepared (m : CreateArgs) (s : State) : State :=
  { s with memorySize := expandedSize s.memorySize (rangeEnd m.offset.val m.size.val) }

@[simp] theorem run_valid (m : CreateArgs) (s : State) (small : m.size.val ≤ 49152)
    (valid : rangeEnd m.offset.val m.size.val ≤ wordModulus) :
    m.run s = m.attempt (m.prepared s) := by
  by_cases zero : m.size.val = 0
  · simp [run, prepared, withMemory, zero, rangeEnd]
  · simp [rangeEnd, zero] at valid
    simp [run, prepared, withMemory, rangeEnd, zero, valid, Nat.not_lt.mpr small]

@[simp] theorem attempt_unasked (m : CreateArgs) (s checkpoint : State)
    (entry : m.entry s = (checkpoint, none)) :
    m.attempt s = .next (some Word.zero) { checkpoint with returndata := [] } := by
  simp [attempt, entry]

theorem attempt_asked (m : CreateArgs) (s checkpoint : State) (q : CreateQuestion) (a : Answer)
    (entry : m.entry s = (checkpoint, some q)) (answer : s.outside.createAt s.outside.cursor q = a) :
    m.attempt s = complete checkpoint q a := by simp [attempt, entry, answer]

theorem run_asked (m : CreateArgs) (s checkpoint : State) (q : CreateQuestion)
    (small : m.size.val ≤ 49152) (valid : rangeEnd m.offset.val m.size.val ≤ wordModulus)
    (entry : m.entry (m.prepared s) = (checkpoint, some q)) :
    m.run s = complete checkpoint q (s.outside.createAt s.outside.cursor q) := by
  rw [run_valid m s small valid, attempt_asked m _ _ q _ entry rfl]
  rfl

@[simp] theorem complete_failure (s : State) (q : CreateQuestion) (data : Bytes) :
    complete s q (.failure data) =
      .next (some Word.zero) { s with returndata := data, outside := s.outside.advance } := rfl

@[simp] theorem complete_success (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects)
    (ok : validCode code = true) : complete s q (.success code e) =
    .next (some q.child.call.address) (deployed s q code e) := by simp [complete, ok]

@[simp] theorem complete_bad_code (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects)
    (bad : validCode code = false) : complete s q (.success code e) =
    .next (some Word.zero) { s with returndata := [], outside := s.outside.advance } := by
  simp [complete, bad]

@[simp] theorem entry_checkpoint (m : CreateArgs) (s : State) :
    (m.entry s).1 = if m.blocked s then s else bump s := by
  unfold entry
  split <;> rfl

@[simp] theorem bump_nonce (s : State) :
    ((bump s).accounts s.self).nonce = (s.accounts s.self).nonce + Word.ofNatModulo 1 := by simp [bump]

@[simp] theorem deployed_outside (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects) :
    (deployed s q code e).outside = s.outside.advance := rfl

@[simp] theorem deployed_returndata (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects) :
    (deployed s q code e).returndata = [] := rfl

@[simp] theorem deployed_logs (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects) :
    (deployed s q code e).logs = s.logs ++ e.logs := rfl

theorem deployed_frame (s : State) (q : CreateQuestion) (code : Bytes) (e : Effects) :
    (deployed s q code e).call = s.call ∧ (deployed s q code e).block = s.block ∧
    (deployed s q code e).memory = s.memory ∧ (deployed s q code e).memorySize = s.memorySize :=
  ⟨rfl, rfl, rfl, rfl⟩

end CreateArgs

theorem selfdestruct_paid (s : State) (beneficiary : Word) (ledger : Accounts)
    (paid : s.accounts.transfer? s.self (address160 beneficiary) (s.accounts s.self).balance = some ledger) :
    selfdestruct beneficiary s = .halt (.selfdestruct (address160 beneficiary))
      { s with accounts := if (s.accounts s.self).createdThisTransaction then
          update ledger s.self { ledger s.self with balance := Word.zero, pendingDeletion := true }
        else ledger } := by simp [selfdestruct, Accounts.destroy?, paid]

end Solcore.Evm
