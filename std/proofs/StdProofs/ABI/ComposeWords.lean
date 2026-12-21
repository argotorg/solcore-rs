import StdProofs.ABI.Compose
import StdProofs.ABI.WordReads

/-! `ABI/Compose`'s word encoders at the other one-word results: `bytes4Encoder` and
`bytes32Encoder`, and `u8Encoder` to `u128Encoder`, `i8Encoder` to `i128Encoder` and
`int256Encoder`, each `abi_encode` at its type (`ABI/WordReads`). Each one's buffer theorem
(`bytes4Buffer`, `u8Buffer`, …) gives the bytes RETURN shows: the word std's encoder stores,
`bytes4Wire w` for a `bytes4`, the masked word for `uintN`, the sign-extended word for `intN`. -/
namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI Tactic
open Core (Word wordModulus)

solcore_data bytes4Encoder : Program → Value → EvalM Value :=
  fun p v => applyFunction p EncodeBytes4.instantiation EncodeBytes4.evidence [v]
solcore_data bytes32Encoder : Program → Value → EvalM Value :=
  fun p v => applyFunction p EncodeBytes32.instantiation EncodeBytes32.evidence [v]

theorem bytes4Buffer {p} (ext : Sol.Std.program.Extends p) (w : Word) {s : Evm.State} (space : OutputSpace 64 s) :
    BufferOutput (bytes4Encoder p) (bytes4Value w) s (Evm.wordBytes (bytes4Wire w)) (wordEncoded s (bytes4Wire w)) := by
  have fits := space.2
  exact ⟨freePtr s, wordEncoded s (bytes4Wire w), fun cells => abiEncodeBytes4_law ext w ⟨cells,s⟩ fits, by omega,
    wordFinish s _ space⟩

theorem bytes32Buffer {p} (ext : Sol.Std.program.Extends p) (w : Word) {s : Evm.State} (space : OutputSpace 64 s) :
    BufferOutput (bytes32Encoder p) (bytes32Value w) s (Evm.wordBytes w) (wordEncoded s w) := by
  have fits := space.2
  exact ⟨freePtr s, wordEncoded s w, fun cells => abiEncodeBytes32_law ext w ⟨cells,s⟩ fits, by omega,
    wordFinish s _ space⟩

open Widths in
run_cmd do
  let widths : List Width := ([8, 16, 32, 64, 128].map fun bits => { bits, signed := false }) ++
    ([8, 16, 32, 64, 128, 256].map fun bits => { bits, signed := true })
  for w in widths do
    let x := mkIdent `w
    let stored ← if !w.signed then `(($x).bitAnd $(w.max))
      else if w.bits == 256 then `($x) else `(($(← w.index)).signExtend $x)
    let name := if w.signed && w.bits == 256 then "int256" else w.short.decapitalize
    let encoder := nameOf s!"{name}Encoder"
    let encode := nameOf s!"Encode{w.short}"
    elabCommand (← `(solcore_data $encoder : Program → Value → EvalM Value :=
      fun p v => applyFunction p $(suffixed encode "instantiation") $(suffixed encode "evidence") [v]))
    elabCommand (← `(theorem $(nameOf s!"{name}Buffer") {p} (ext : Sol.Std.program.Extends p) ($x : Word)
        {s : Evm.State} (space : OutputSpace 64 s) :
        BufferOutput ($encoder p) ($(w.value) $x) s (Evm.wordBytes $stored) (wordEncoded s $stored) := by
      have fits := space.2
      exact ⟨freePtr s, wordEncoded s $stored,
        fun cells => $(nameOf s!"abiEncode{w.short}_law") ext $x ⟨cells,s⟩ fits, by omega, wordFinish s _ space⟩))

end Solcore.Prove.StdLaws
