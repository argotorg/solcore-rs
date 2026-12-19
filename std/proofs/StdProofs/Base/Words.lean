import StdProofs.Comparison

/-! Word facts that several of std's proofs restate: the bounds of a 32-byte read, `iszero` as a
flag, and `0 * b`. Each is the one statement of its kind; a proof that needs it imports this module
instead of proving its own copy. -/

namespace Solcore.Prove.StdLaws
open Core (Word wordModulus)

/-- A 32-byte read at `ptr + off` that ends by `last`: the sum does not wrap, and the read's end
is in bounds. -/
theorem wordRead_fits {ptr off last : Word} (bound : ptr.val + off.val + 32 ≤ last.val) :
    ptr.val + off.val ≤ last.val ∧ (ptr.add off).val + 32 ≤ last.val := by
  have := last.isLt
  have sum : (ptr.add off).val = ptr.val + off.val := Nat.mod_eq_of_lt (by omega)
  omega

/-- `iszero` gives `flagWord` of the test. -/
theorem iszero_eq_flagWord (v : Word) (s : Evm.State) :
    Evm.iszero v s = flagWord (decide (v = Word.zero)) := by
  change flagWord (v == Word.zero) = _
  rw [Bool.beq_eq_decide_eq]

/-- `0 * b = 0`, the other side of `Word.mul_zero`. -/
@[simp] theorem word_zero_mul (b : Word) : Word.zero.mul b = Word.zero :=
  Fin.ext (by simp [Word.mul, Fin.val_mul, Word.zero])

end Solcore.Prove.StdLaws
