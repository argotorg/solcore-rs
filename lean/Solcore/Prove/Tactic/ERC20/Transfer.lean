import Solcore.Prove.Tactic.ERC20.Mint
import Solcore.Prove.Tactic.ERC20.Require

namespace Solcore.Prove.Tactic.ERC20
open SourceSemantics Dynamic Eval
open Core (Word)

/-- The source literal for "token/insufficient-balance" as one big-endian word. -/
def insufficientBalance := Word.ofNatModulo 0x746f6b656e2f696e73756666696369656e742d62616c616e6365

solcore_prepare Sol.Main.main.MiniERC20.contract["transferFrom"] as Transfer

variable {p : SourceSemantics.Program} (ext : Sol.Main.program.Extends p) (ops : AssemblyLaws p)
include ext ops

@[solcore_law] theorem holder_law (dst amount : Word) (h : Heap)
    (slots : balanceSlot (Evm.caller h.evm) ≠ balanceSlot dst)
    (bal : SubFits (balanceOf h.evm (Evm.caller h.evm)) amount)
    (room : AddFits (balanceOf h.evm dst) amount) :
    CallOutcome (applyFunction p Transfer.instantiation []
      [addressValue (Evm.caller h.evm), addressValue dst, uintValue amount]) h
      (.ok (.bool true)) (afterTransfer h.evm (Evm.caller h.evm) dst amount) := by
  have std := Sol.Main.extends.trans ext
  obtain ⟨base, word, read, rev, msg⟩ := ops
  obtain ⟨caller, add, mem, hash, store⟩ := base
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot] at distinct bal room
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, checkedResult, checkedState, bal, room]

@[solcore_law] theorem allowed_law (src dst amount : Word) (h : Heap)
    (other : src ≠ Evm.caller h.evm) (slots : balanceSlot src ≠ balanceSlot dst)
    (sourceKey : allowanceSlot src (Evm.caller h.evm) ≠ balanceSlot src)
    (destKey : allowanceSlot src (Evm.caller h.evm) ≠ balanceSlot dst)
    (finite : allowanceOf h.evm src (Evm.caller h.evm) ≠ Word.maximum)
    (allowed : SubFits (allowanceOf h.evm src (Evm.caller h.evm)) amount)
    (bal : SubFits (balanceOf h.evm src) amount) (room : AddFits (balanceOf h.evm dst) amount) :
    CallOutcome (applyFunction p Transfer.instantiation [] [addressValue src, addressValue dst, uintValue amount]) h
      (.ok (.bool true)) (afterAllowed h.evm src dst (Evm.caller h.evm) amount) := by
  have std := Sol.Main.extends.trans ext
  obtain ⟨base, word, read, rev, msg⟩ := ops
  obtain ⟨caller, add, mem, hash, store⟩ := base
  have sd := Ne.symm slots
  have sa := Ne.symm sourceKey
  have da := Ne.symm destKey
  simp only [balanceOf, balanceSlot, allowanceOf, allowanceSlot] at sd sa da bal room finite allowed
  solcore_run Transfer [afterAllowed, balanceOf, balanceSlot, allowanceOf, allowanceSlot,
    checkedResult, checkedState, other, finite, allowed, bal, room]

@[solcore_law] theorem insufficient_law (src dst amount : Word) (h : Heap) (low : balanceOf h.evm src < amount) :
    CallOutcome (applyFunction p Transfer.instantiation [] [addressValue src, addressValue dst, uintValue amount]) h
      (.error (.fault (.halted (.revert (Evm.wordBytes insufficientBalance)))))
      (messageState insufficientBalance (hashMemory balancesSlot src h.evm)) := by
  have std := Sol.Main.extends.trans ext
  obtain ⟨base, word, read, rev, msg⟩ := ops
  obtain ⟨caller, add, mem, hash, store⟩ := base
  have lacks := Fin.not_le.mpr low
  simp only [balanceOf, balanceSlot] at lacks
  solcore_run Transfer [insufficientBalance, lacks]

theorem AssumingAssembly.transferFrom_holder (caller dst amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (slots : balanceSlot caller ≠ balanceSlot dst) (bal : SubFits (balanceOf s caller) amount)
    (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue caller, addressValue dst, uintValue amount] s
      (.bool true) (afterTransfer s caller dst amount) := by
  subst caller
  apply returns_of_outcome
  intro h start
  subst s
  have run := holder_law ext ops dst amount h slots bal room
  rw [applyFunction_of_instance (Transfer.instance_eq p ext)] at run
  exact ⟨_, run, rfl⟩

theorem AssumingAssembly.transferFrom_allowed (src dst caller amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (other : src ≠ caller) (slots : balanceSlot src ≠ balanceSlot dst)
    (sourceKey : allowanceSlot src caller ≠ balanceSlot src) (destKey : allowanceSlot src caller ≠ balanceSlot dst)
    (finite : allowanceOf s src caller ≠ Word.maximum) (allowed : SubFits (allowanceOf s src caller) amount)
    (bal : SubFits (balanceOf s src) amount) (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (.bool true) (afterAllowed s src dst caller amount) := by
  subst caller
  apply returns_of_outcome
  intro h start
  subst s
  have run := allowed_law ext ops src dst amount h other slots sourceKey destKey finite allowed bal room
  rw [applyFunction_of_instance (Transfer.instance_eq p ext)] at run
  exact ⟨_, run, rfl⟩

theorem AssumingAssembly.transferFrom_insufficient (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    Reverts p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (Evm.wordBytes insufficientBalance) := by
  apply reverts_of_outcome (reason := .halted (.revert (Evm.wordBytes insufficientBalance))) rfl
  intro h start
  subst s
  have run := insufficient_law ext ops src dst amount h low
  rw [applyFunction_of_instance (Transfer.instance_eq p ext)] at run
  exact ⟨_, run⟩

omit ops

/-- The prototype postcondition is `r = true ∧ balanceOf final caller = (balanceOf s caller).sub amount
∧ balanceOf final dst = (balanceOf s dst).add amount`. -/
theorem transferFrom_holder (caller dst amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (slots : balanceSlot caller ≠ balanceSlot dst) (bal : SubFits (balanceOf s caller) amount)
    (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue caller, addressValue dst, uintValue amount] s
      (.bool true) (afterTransfer s caller dst amount) :=
  AssumingAssembly.transferFrom_holder ext (AssemblyLaws.of_extends ext)
    caller dst amount s calledBy slots bal room

/-- The prototype postcondition is `r = true ∧ balanceOf final src = (balanceOf s src).sub amount
∧ balanceOf final dst = (balanceOf s dst).add amount
∧ allowanceOf final src caller = (allowanceOf s src caller).sub amount`. -/
theorem transferFrom_allowed (src dst caller amount : Word) (s : Evm.State) (calledBy : Evm.caller s = caller)
    (other : src ≠ caller) (slots : balanceSlot src ≠ balanceSlot dst)
    (sourceKey : allowanceSlot src caller ≠ balanceSlot src) (destKey : allowanceSlot src caller ≠ balanceSlot dst)
    (finite : allowanceOf s src caller ≠ Word.maximum) (allowed : SubFits (allowanceOf s src caller) amount)
    (bal : SubFits (balanceOf s src) amount) (room : AddFits (balanceOf s dst) amount) :
    Returns p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (.bool true) (afterAllowed s src dst caller amount) :=
  AssumingAssembly.transferFrom_allowed ext (AssemblyLaws.of_extends ext)
    src dst caller amount s calledBy other slots sourceKey destKey finite allowed bal room

/-- The prototype postcondition admits only a fault with `data = wordBytes insufficientBalance`.
The first require checks the source balance before any allowance or destination lookup. -/
theorem transferFrom_insufficient (src dst amount : Word) (s : Evm.State) (low : balanceOf s src < amount) :
    Reverts p (Transfer.body p) [] [addressValue src, addressValue dst, uintValue amount] s
      (Evm.wordBytes insufficientBalance) :=
  AssumingAssembly.transferFrom_insufficient ext (AssemblyLaws.of_extends ext) src dst amount s low

end Solcore.Prove.Tactic.ERC20
