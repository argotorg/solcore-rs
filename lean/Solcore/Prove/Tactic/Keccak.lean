import Solcore.Evm.Memory
import Lean.Elab.Tactic

/-! Keccak-256 as the kernel evaluates it fast: `Keccak.hashBytes`, equal to `Evm.hashBytes` on
every input (`Keccak.hashBytes_eq`).

`decide +kernel` on a closed hash makes the kernel evaluate the model. The model's permutation
updates an array lane by lane, and the kernel takes about four seconds a block over it. `Words`
states the rounds over the list of the 25 lanes, by one pattern a step, and the kernel takes about
a tenth of a second a block over that. `round_lanes` shows that a round of the model is that round:
both sides unfold to the same 25 words, and the kernel checks it. The absorber around the
permutation is the model's own.

The model's definitions are private to `Solcore.Abi.Keccak256`. `Model` repeats them under names
this file can use, and `hash_eq_model` holds by `rfl`, so it stops checking when the model
changes.

For a closed hash, rewrite by `Keccak.hashBytes_eq` and then `decide +kernel`, or give the
evaluator's value to `Keccak.hashBytes_of`. -/

set_option autoImplicit false

namespace Solcore.Prove.Tactic.Keccak
open Solcore.ContractRuntime

/-! The model's definitions, repeated. -/
namespace Model

abbrev State := Array UInt64

def rateBytes : Nat := 136

def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082,
  0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088,
  0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b,
  0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080,
  0x0000000080000001, 0x8000000080008008
]

def rotationOffsets : Array Nat := #[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14
]

def rotateLeft (value : UInt64) (distance : Nat) : UInt64 :=
  UInt64.ofBitVec (value.toBitVec.rotateLeft distance)

def columnParity (state : State) (x : Nat) : UInt64 :=
  (List.range 5).foldl
    (fun parity y => parity ^^^ state[x + 5 * y]!) 0

def theta (state : State) : State :=
  let parities := (List.range 5).map (columnParity state) |>.toArray
  let deltas := (List.range 5).map (fun x =>
    parities[(x + 4) % 5]! ^^^ rotateLeft parities[(x + 1) % 5]! 1)
  (List.range 25).foldl
    (fun next index => next.set! index
      (state[index]! ^^^ deltas[index % 5]!))
    state

def rhoPi (state : State) : State :=
  (List.range 25).foldl (fun next index =>
    let x := index % 5
    let y := index / 5
    let target := y + 5 * ((2 * x + 3 * y) % 5)
    next.set! target (rotateLeft state[index]! rotationOffsets[index]!))
    (Array.replicate 25 0)

def chi (state : State) : State :=
  (List.range 25).foldl (fun next index =>
    let x := index % 5
    let y := index / 5
    let first := state[((x + 1) % 5) + 5 * y]!
    let second := state[((x + 2) % 5) + 5 * y]!
    next.set! index (state[index]! ^^^ (~~~first &&& second)))
    state

def round (state : State) (constant : UInt64) : State :=
  let state := chi (rhoPi (theta state))
  state.set! 0 (state[0]! ^^^ constant)

def permute (state : State) : State :=
  roundConstants.foldl round state

def loadLaneLE (bytes : Bytes) (offset : Nat) : UInt64 :=
  (List.range 8).foldl (fun lane index =>
    lane ||| (bytes.get! (offset + index)).toUInt64 <<<
      UInt64.ofNat (8 * index)) 0

def absorbBlock (state : State) (bytes : Bytes) (offset : Nat) : State :=
  let absorbed := (List.range 17).foldl (fun next lane =>
    next.set! lane (state[lane]! ^^^ loadLaneLE bytes (offset + 8 * lane)))
    state
  permute absorbed

def padding (input : Bytes) : Bytes :=
  let remaining := rateBytes - input.size % rateBytes
  if remaining = 1 then
    input.push 0x81
  else
    input.push 0x01
      |>.append ((List.replicate (remaining - 2) 0).toByteArray)
      |>.push 0x80


def absorb (input : Bytes) : State :=
  let padded := padding input
  (List.range (padded.size / rateBytes)).foldl
    (fun state block => absorbBlock state padded (block * rateBytes))
    (Array.replicate 25 0)

def laneBytesLE (lane : UInt64) : List UInt8 :=
  (List.range 8).map fun index =>
    UInt8.ofNat ((lane >>> UInt64.ofNat (8 * index)).toNat % 256)

def hash (input : Bytes) : Bytes :=
  let state := absorb input
  ((List.range 4).flatMap fun lane => laneBytesLE state[lane]!).toByteArray

end Model

/-- The model's hash is the repeated one. -/
theorem hash_eq_model : Abi.V1.Keccak256.hash = Model.hash := rfl

/-! The rounds over the list of a state's 25 lanes. -/
namespace Words

/-- A column's parity, in the order the model folds it. -/
def parity (a b c d e : UInt64) : UInt64 := 0 ^^^ a ^^^ b ^^^ c ^^^ d ^^^ e

/-- Theta: every lane xored with its column's delta. -/
def theta : List UInt64 → List UInt64
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, a23, a24] =>
    let c0 := parity a0 a5 a10 a15 a20
    let c1 := parity a1 a6 a11 a16 a21
    let c2 := parity a2 a7 a12 a17 a22
    let c3 := parity a3 a8 a13 a18 a23
    let c4 := parity a4 a9 a14 a19 a24
    let d0 := c4 ^^^ Model.rotateLeft c1 1
    let d1 := c0 ^^^ Model.rotateLeft c2 1
    let d2 := c1 ^^^ Model.rotateLeft c3 1
    let d3 := c2 ^^^ Model.rotateLeft c4 1
    let d4 := c3 ^^^ Model.rotateLeft c0 1
    [a0 ^^^ d0, a1 ^^^ d1, a2 ^^^ d2, a3 ^^^ d3, a4 ^^^ d4, a5 ^^^ d0, a6 ^^^ d1, a7 ^^^ d2,
     a8 ^^^ d3, a9 ^^^ d4, a10 ^^^ d0, a11 ^^^ d1, a12 ^^^ d2, a13 ^^^ d3, a14 ^^^ d4, a15 ^^^ d0,
     a16 ^^^ d1, a17 ^^^ d2, a18 ^^^ d3, a19 ^^^ d4, a20 ^^^ d0, a21 ^^^ d1, a22 ^^^ d2,
     a23 ^^^ d3, a24 ^^^ d4]
  | other => other

/-- Rho and pi: every lane rotated and moved, listed by where it lands. -/
def rhoPi : List UInt64 → List UInt64
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, a23, a24] =>
    [Model.rotateLeft a0 0, Model.rotateLeft a6 44, Model.rotateLeft a12 43,
     Model.rotateLeft a18 21, Model.rotateLeft a24 14, Model.rotateLeft a3 28,
     Model.rotateLeft a9 20, Model.rotateLeft a10 3, Model.rotateLeft a16 45,
     Model.rotateLeft a22 61, Model.rotateLeft a1 1, Model.rotateLeft a7 6,
     Model.rotateLeft a13 25, Model.rotateLeft a19 8, Model.rotateLeft a20 18,
     Model.rotateLeft a4 27, Model.rotateLeft a5 36, Model.rotateLeft a11 10,
     Model.rotateLeft a17 15, Model.rotateLeft a23 56, Model.rotateLeft a2 62,
     Model.rotateLeft a8 55, Model.rotateLeft a14 39, Model.rotateLeft a15 41,
     Model.rotateLeft a21 2]
  | other => other

/-- Chi: every lane xored with the next two of its row. -/
def chi : List UInt64 → List UInt64
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, a23, a24] =>
    [a0 ^^^ (~~~a1 &&& a2), a1 ^^^ (~~~a2 &&& a3), a2 ^^^ (~~~a3 &&& a4), a3 ^^^ (~~~a4 &&& a0),
     a4 ^^^ (~~~a0 &&& a1), a5 ^^^ (~~~a6 &&& a7), a6 ^^^ (~~~a7 &&& a8), a7 ^^^ (~~~a8 &&& a9),
     a8 ^^^ (~~~a9 &&& a5), a9 ^^^ (~~~a5 &&& a6), a10 ^^^ (~~~a11 &&& a12),
     a11 ^^^ (~~~a12 &&& a13), a12 ^^^ (~~~a13 &&& a14), a13 ^^^ (~~~a14 &&& a10),
     a14 ^^^ (~~~a10 &&& a11), a15 ^^^ (~~~a16 &&& a17), a16 ^^^ (~~~a17 &&& a18),
     a17 ^^^ (~~~a18 &&& a19), a18 ^^^ (~~~a19 &&& a15), a19 ^^^ (~~~a15 &&& a16),
     a20 ^^^ (~~~a21 &&& a22), a21 ^^^ (~~~a22 &&& a23), a22 ^^^ (~~~a23 &&& a24),
     a23 ^^^ (~~~a24 &&& a20), a24 ^^^ (~~~a20 &&& a21)]
  | other => other

/-- Iota: the round constant into the first lane. -/
def iota (constant : UInt64) : List UInt64 → List UInt64
  | a0 :: rest => (a0 ^^^ constant) :: rest
  | [] => []

/-- One round. -/
def round (lanes : List UInt64) (constant : UInt64) : List UInt64 :=
  iota constant (chi (rhoPi (theta lanes)))

/-- The 24 rounds, over the model's own constants. -/
def permute (lanes : List UInt64) : List UInt64 :=
  Model.roundConstants.toList.foldl round lanes

end Words

/-- The model's permutation, by the rounds over the list of lanes. -/
def permute (state : Array UInt64) : Array UInt64 := (Words.permute state.toList).toArray

/-- The model's `absorbBlock` with `permute`. -/
def absorbBlock (state : Array UInt64) (bytes : Bytes) (offset : Nat) : Array UInt64 :=
  let absorbed := (List.range 17).foldl (fun next lane =>
    next.set! lane (state[lane]! ^^^ Model.loadLaneLE bytes (offset + 8 * lane)))
    state
  permute absorbed

/-- The model's `absorb` with `permute`. -/
def absorb (input : Bytes) : Array UInt64 :=
  let padded := Model.padding input
  (List.range (padded.size / Model.rateBytes)).foldl
    (fun state block => absorbBlock state padded (block * Model.rateBytes))
    (Array.replicate 25 0)

/-- The model's `hash` with `permute`. -/
def hash (input : Bytes) : Bytes :=
  let state := absorb input
  ((List.range 4).flatMap fun lane => Model.laneBytesLE state[lane]!).toByteArray

/-- `Evm.hashBytes` over `hash`. -/
def hashBytes (bytes : Evm.Bytes) : Core.Word :=
  Evm.wordOfBytes (hash ⟨bytes.toArray⟩).data.toList

open Lean Elab Tactic Meta in
/-- Closes `lhs = rhs` with `Eq.refl lhs`. Only the kernel checks that the two sides unfold to the
same term: the elaborator's own check of `round_lanes` runs out of heartbeats. -/
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (← mkEqRefl lhs)

/-- A round of the model on a state written out is the round over the list of its lanes. -/
theorem round_lanes
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
      rc : UInt64) :
    Model.round
      #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24] rc =
      (Words.round
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
         a20, a21, a22, a23, a24] rc).toArray := by
  kernel_rfl

private theorem cons_of_length {α : Type} {n : Nat} {l : List α} (h : l.length = n + 1) :
    ∃ a t, l = a :: t ∧ t.length = n := by
  cases l with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl, by simpa using h⟩

private theorem lanes_of_length (l0 : List UInt64) (h0 : l0.length = 25) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24,
      l0 =
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
         a20, a21, a22, a23, a24] := by
  obtain ⟨a0, l1, rfl, h1⟩ := cons_of_length h0
  obtain ⟨a1, l2, rfl, h2⟩ := cons_of_length h1
  obtain ⟨a2, l3, rfl, h3⟩ := cons_of_length h2
  obtain ⟨a3, l4, rfl, h4⟩ := cons_of_length h3
  obtain ⟨a4, l5, rfl, h5⟩ := cons_of_length h4
  obtain ⟨a5, l6, rfl, h6⟩ := cons_of_length h5
  obtain ⟨a6, l7, rfl, h7⟩ := cons_of_length h6
  obtain ⟨a7, l8, rfl, h8⟩ := cons_of_length h7
  obtain ⟨a8, l9, rfl, h9⟩ := cons_of_length h8
  obtain ⟨a9, l10, rfl, h10⟩ := cons_of_length h9
  obtain ⟨a10, l11, rfl, h11⟩ := cons_of_length h10
  obtain ⟨a11, l12, rfl, h12⟩ := cons_of_length h11
  obtain ⟨a12, l13, rfl, h13⟩ := cons_of_length h12
  obtain ⟨a13, l14, rfl, h14⟩ := cons_of_length h13
  obtain ⟨a14, l15, rfl, h15⟩ := cons_of_length h14
  obtain ⟨a15, l16, rfl, h16⟩ := cons_of_length h15
  obtain ⟨a16, l17, rfl, h17⟩ := cons_of_length h16
  obtain ⟨a17, l18, rfl, h18⟩ := cons_of_length h17
  obtain ⟨a18, l19, rfl, h19⟩ := cons_of_length h18
  obtain ⟨a19, l20, rfl, h20⟩ := cons_of_length h19
  obtain ⟨a20, l21, rfl, h21⟩ := cons_of_length h20
  obtain ⟨a21, l22, rfl, h22⟩ := cons_of_length h21
  obtain ⟨a22, l23, rfl, h23⟩ := cons_of_length h22
  obtain ⟨a23, l24, rfl, h24⟩ := cons_of_length h23
  obtain ⟨a24, l25, rfl, h25⟩ := cons_of_length h24
  cases l25 with
  | nil => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, rfl⟩
  | cons _ _ => simp at h25

private theorem round_of_length (l : List UInt64) (rc : UInt64) (h : l.length = 25) :
    Model.round l.toArray rc = (Words.round l rc).toArray := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, rfl⟩ := lanes_of_length l h
  exact round_lanes a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
    a22 a23 a24 rc

private theorem round_length (l : List UInt64) (rc : UInt64) (h : l.length = 25) :
    (Words.round l rc).length = 25 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, rfl⟩ := lanes_of_length l h
  rfl

private theorem foldl_round (cs l : List UInt64) (h : l.length = 25) :
    cs.foldl Model.round l.toArray = (cs.foldl Words.round l).toArray ∧
      (cs.foldl Words.round l).length = 25 := by
  induction cs generalizing l with
  | nil => exact ⟨rfl, h⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, round_of_length l c h]
    exact ih _ (round_length l c h)

/-- On a state of 25 lanes the model's permutation is `permute`, and it leaves 25 lanes. -/
theorem permute_eq (state : Array UInt64) (h : state.size = 25) :
    Model.permute state = permute state ∧ (Model.permute state).size = 25 := by
  have fold := foldl_round Model.roundConstants.toList state.toList h
  have eq : Model.permute state = permute state := by
    unfold Model.permute permute Words.permute
    rw [← Array.foldl_toList]
    simpa using fold.1
  refine ⟨eq, ?_⟩
  rw [eq]
  simpa [permute, Words.permute] using fold.2

private theorem size_foldl_set (value : Nat → UInt64) (lanes : List Nat) (init : Array UInt64) :
    (lanes.foldl (fun next lane => next.set! lane (value lane)) init).size = init.size := by
  induction lanes generalizing init with
  | nil => rfl
  | cons lane lanes ih =>
    rw [List.foldl_cons, ih]
    simp

private theorem absorbBlock_eq (state : Array UInt64) (bytes : Bytes) (offset : Nat)
    (h : state.size = 25) :
    Model.absorbBlock state bytes offset = absorbBlock state bytes offset ∧
      (Model.absorbBlock state bytes offset).size = 25 := by
  unfold Model.absorbBlock absorbBlock
  exact permute_eq _ ((size_foldl_set _ _ _).trans h)

private theorem foldl_blocks (padded : Bytes) (blocks : List Nat) (state : Array UInt64)
    (h : state.size = 25) :
    blocks.foldl (fun state block => Model.absorbBlock state padded (block * Model.rateBytes)) state =
      blocks.foldl (fun state block => absorbBlock state padded (block * Model.rateBytes)) state := by
  induction blocks generalizing state with
  | nil => simp only [List.foldl_nil]
  | cons block blocks ih =>
    have step := absorbBlock_eq state padded (block * Model.rateBytes) h
    simp only [List.foldl_cons]
    rw [← step.1]
    exact ih _ step.2

private theorem absorb_eq (input : Bytes) : Model.absorb input = absorb input := by
  unfold Model.absorb absorb
  exact foldl_blocks _ _ _ (by simp)

/-- The model's hash is `hash` on every input. -/
theorem hash_eq (input : Bytes) : Abi.V1.Keccak256.hash input = hash input := by
  rw [hash_eq_model]
  unfold Model.hash hash
  rw [absorb_eq]

/-- The EVM's hash of bytes is `hashBytes` on every input. -/
theorem hashBytes_eq (bytes : Evm.Bytes) : Evm.hashBytes bytes = hashBytes bytes := by
  unfold Evm.hashBytes hashBytes
  rw [hash_eq]

/-- The EVM's hash of bytes, from the evaluator's value: `Keccak.hashBytes_of (by decide +kernel)`. -/
theorem hashBytes_of {bytes : Evm.Bytes} {word : Core.Word} (h : hashBytes bytes = word) :
    Evm.hashBytes bytes = word :=
  (hashBytes_eq bytes).trans h

end Solcore.Prove.Tactic.Keccak
