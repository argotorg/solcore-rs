import Solcore.Evm.Operations

/-! Extensional comparison of two frame states from one initial world. -/
namespace Solcore.Prove.Comparison
open Core Evm

/-- All changes from the common initial function are in the listed keys. -/
def Supported {K V : Type} (keys : List K) (initial final : K → V) : Prop :=
  ∀ k, k ∉ keys → final k = initial k

theorem completeFootprint {K V : Type} {initial left right : K → V} {keys : List K}
    (onKeys : ∀ k ∈ keys, left k = right k)
    (leftSupport : Supported keys initial left) (rightSupport : Supported keys initial right) :
    left = right := by
  funext k
  by_cases h : k ∈ keys
  · exact onKeys k h
  · exact (leftSupport k h).trans (rightSupport k h).symm

theorem supported_update {K V : Type} [DecidableEq K] {initial current : K → V}
    {keys : List K} (h : Supported keys initial current) (key : K) (v : V) :
    Supported (key :: keys) initial (update current key v) := by
  intro k hk
  simp only [List.mem_cons, not_or] at hk
  simpa [update, hk.1] using h k hk.2

theorem supported_writeBytes {initial current : Nat → Byte} {keys : List Nat}
    (h : Supported keys initial current) (offset : Nat) (bs : Bytes) :
    Supported ((List.range' offset bs.length) ++ keys) initial (writeBytes current offset bs) := by
  intro k hk
  simp only [List.mem_append, not_or, List.mem_range'] at hk
  have outside : ¬ (offset ≤ k ∧ k < offset + bs.length) := by
    intro inside
    exact hk.1 ⟨k - offset, by omega, by simp; omega⟩
  simp [writeBytes, outside, h k hk.2]

structure Footprint where
  storage : List Word
  transient : List Word
  memory : List Nat
  accounts : List Word
  otherStorage : List (Word × Word)
  otherTransient : List (Word × Word)

/-- Use a product key for other accounts, so either coordinate can distinguish two runs. -/
def otherStore (s : State) (k : Word × Word) := (s.otherSlots k.1).storage k.2
def transientAt (s : State) (k : Word × Word) := (s.otherSlots k.1).transient k.2

structure Footprint.Covers (f : Footprint) (initial final : State) : Prop where
  storage : Supported f.storage initial.storage final.storage
  transient : Supported f.transient initial.transient final.transient
  memory : Supported f.memory initial.memory final.memory
  accounts : Supported f.accounts initial.accounts final.accounts
  otherStorage : Supported f.otherStorage (otherStore initial) (otherStore final)
  otherTransient : Supported f.otherTransient (transientAt initial) (transientAt final)

structure Footprint.Agrees (f : Footprint) (a b : State) : Prop where
  storage : ∀ k ∈ f.storage, a.storage k = b.storage k
  transient : ∀ k ∈ f.transient, a.transient k = b.transient k
  memory : ∀ k ∈ f.memory, a.memory k = b.memory k
  accounts : ∀ k ∈ f.accounts, a.accounts k = b.accounts k
  otherStorage : ∀ k ∈ f.otherStorage, otherStore a k = otherStore b k
  otherTransient : ∀ k ∈ f.otherTransient, transientAt a k = transientAt b k
  size : a.memorySize = b.memorySize
  returndata : a.returndata = b.returndata
  logs : a.logs = b.logs
  call : a.call = b.call
  block : a.block = b.block
  outside : a.outside = b.outside
  objectView : a.objectView? = b.objectView?

private theorem slots_eq {a b : Slots} (hs : a.storage = b.storage) (ht : a.transient = b.transient) :
    a = b := by cases a; cases b; congr

theorem wholeState {f : Footprint} {initial a b : State}
    (ha : f.Covers initial a) (hb : f.Covers initial b) (eqs : f.Agrees a b) : a = b := by
  have s := completeFootprint eqs.storage ha.storage hb.storage
  have t := completeFootprint eqs.transient ha.transient hb.transient
  have m := completeFootprint eqs.memory ha.memory hb.memory
  have ac := completeFootprint eqs.accounts ha.accounts hb.accounts
  have os := completeFootprint eqs.otherStorage ha.otherStorage hb.otherStorage
  have ot := completeFootprint eqs.otherTransient ha.otherTransient hb.otherTransient
  have oth : a.otherSlots = b.otherSlots := by
    funext addr
    have s' : (a.otherSlots addr).storage = (b.otherSlots addr).storage :=
      funext fun k => congrFun os (addr, k)
    have t' : (a.otherSlots addr).transient = (b.otherSlots addr).transient :=
      funext fun k => congrFun ot (addr, k)
    exact slots_eq s' t'
  cases a; cases b; cases eqs; congr

end Solcore.Prove.Comparison
