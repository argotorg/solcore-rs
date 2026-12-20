import Solcore.Evm.Yul.Equations

/-! Symbolic executions used by storage and contract proofs. -/

set_option autoImplicit false

namespace Tests.EvmYul

open Solcore.Core (Word)
open Solcore.Evm hiding Block
open Solcore.Evm.Yul

private abbrev src (i : Nat) : Expr := .var (.source i)
private abbrev num (n : Nat) : Expr := .lit (.word (Word.ofNatModulo n))
private abbrev op (o : Opcode) (a b : Expr) : Expr := .call (.opcode o) (.cons a (.cons b .nil))
private abbrev unary (o : Opcode) (a : Expr) : Expr := .call (.opcode o) (.cons a .nil)

theorem storage_roundtrip (fuel : Nat) (source : Source) (slot value : Word) (s : State)
    (hs : source 0 = some slot) (hv : source 1 = some value) :
    Block.run fuel (.cons (.expr (op .sstore (src 0) (src 1)))
      (.cons (.assign [.source 2] (unary .sload (src 0))) .nil)) source s =
    .done (update source 2 (some value)) (sstore slot value s) := by
  simp [Frame.read, hs, hv]

private def mappingBlock : Block :=
  .cons (.expr (op .mstore (num 0) (src 0)))
    (.cons (.expr (op .mstore (num 32) (src 1)))
      (.cons (.assign [.source 2] (op .keccak256 (num 0) (num 64))) .nil))

private theorem read_mapping (mem : Nat → Byte) (key base : Word) :
    readBytes (writeWord (writeWord mem 0 key) 32 base) 0 64 =
      wordBytes key ++ wordBytes base := by
  have split (m : Nat → Byte) : readBytes m 0 64 = readBytes m 0 32 ++ readBytes m 32 32 := by
    simp only [readBytes, show 64 = 32 + 32 by decide, List.range_add, List.map_append,
      List.map_map, Nat.zero_add, Function.comp_def]
  rw [split, readBytes_writeWord_disjoint _ 0 32 32 _ (by decide)]
  have atWord (m : Nat → Byte) (i : Nat) (v : Word) :
      readBytes (writeWord m i v) i 32 = wordBytes v := by
    unfold writeWord
    rw [← wordBytes_length v, readBytes_writeBytes]
  rw [atWord, atWord]

theorem mapping_hash (fuel : Nat) (source : Source) (key base : Word) (s : State)
    (hk : source 0 = some key) (hb : source 1 = some base) :
    mappingBlock.run fuel source s =
    .done (update source 2 (some (hashBytes (wordBytes key ++ wordBytes base))))
      { s with memory := writeWord (writeWord s.memory 0 key) 32 base,
               memorySize := max s.memorySize 64 } := by
  simp [mappingBlock, op, src, num, Frame.read, hk, hb, mstore, keccak256,
    withMemory, show (Word.ofNatModulo 0).val = 0 by decide,
    show (Word.ofNatModulo 32).val = 32 by decide, show (Word.ofNatModulo 64).val = 64 by decide,
    show 32 ≤ Solcore.Core.wordModulus by decide, show 64 ≤ Solcore.Core.wordModulus by decide,
    read_mapping, Nat.max_assoc]

private def comparison : Block :=
  .cons (.if_ (op .lt (src 0) (src 1)) (.cons (.assign [.source 2] (num 1)) .nil)) .nil

theorem comparison_true (fuel : Nat) (source : Source) (x y : Word) (s : State)
    (hx : source 0 = some x) (hy : source 1 = some y) (h : x < y) :
    comparison.run fuel source s = .done (update source 2 (some (Word.ofNatModulo 1))) s := by
  have flag : lt x y s = Word.ofNatModulo 1 := by unfold lt; simp [h]; rfl
  have nz : Word.ofNatModulo 1 ≠ Word.zero := by decide
  simp [comparison, op, src, num, Frame.read, hx, hy, flag, nz]

theorem comparison_false (fuel : Nat) (source : Source) (x y : Word) (s : State)
    (hx : source 0 = some x) (hy : source 1 = some y) (h : ¬ x < y) :
    comparison.run fuel source s = .done source s := by
  have flag : lt x y s = Word.zero := by unfold lt; simp [h]; rfl
  simp [comparison, op, src, Frame.read, hx, hy, flag]

theorem storage_revert (fuel : Nat) (source : Source) (slot value : Word) (s : State)
    (hs : source 0 = some slot) (hv : source 1 = some value) :
    Block.run fuel (.cons (.expr (op .sstore (src 0) (src 1)))
      (.cons (.expr (op .revert (num 0) (num 0))) .nil)) source s =
    .halt (.revert []) (sstore slot value s) := by
  simp [Frame.read, hs, hv, revert, withMemory, Word.ofNatModulo]

end Tests.EvmYul
