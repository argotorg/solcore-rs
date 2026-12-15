import StdProofs
import Sol.Main

/-! A token in the playground's style, the module `token` of `Sol.Main`, proved with std's laws
alone. `transfer` takes the sender from `msgSender()`, checks the balance with `require` and a
custom error, moves the amount with checked `-` and `+`, and logs `Transfer` with `log3`; `share`
returns `a * b / c`. Each proof is `solcore_run` with definitions and arithmetic or slot facts:
no std body is opened by hand. -/

namespace Solcore.Prove.StdProofsTest.Token
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Solcore.Prove.Tactic (nominalWord)

solcore_field Sol.Main.token.Token.contract["balances"] as Balances, balancesSlot
solcore_prepare Sol.Main.token.topic.definition as Topic
solcore_prepare Sol.Main.token.Token.contract["transfer"] as Transfer
solcore_prepare Sol.Main.token.Token.contract["share"] as Share

def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)

/-- `InsufficientBalance()`: the first four bytes of its keccak256. -/
def insufficientBalance : Word := Word.ofNatModulo 0xf4d678b8

/-- keccak256("Transfer(address,address,uint256)"), ERC-20's `Transfer` topic. The run computes
it from the bytes that `topic` hashes. -/
def transferTopic : Word :=
  Word.ofNatModulo 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef

/-- Write the sender's balance, then the recipient's (the last mapping hash used the recipient),
put the amount at word 0 and append the `Transfer` log of that word. -/
def afterTransfer (s : Evm.State) (sender to amount : Word) : Evm.State :=
  let stored := Evm.sstore (balanceSlot to) ((balanceOf s to).add amount)
    (Evm.sstore (balanceSlot sender) ((balanceOf s sender).sub amount) (hashMemory balancesSlot to s))
  { stored with
    memory := Evm.writeWord stored.memory 0 amount
    memorySize := max stored.memorySize 32
    logs := stored.logs ++ [⟨[transferTopic, sender, to], Evm.wordBytes amount⟩] }

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- The contract's `topic` hashes its string with std's `keccakLit` and wraps the word. -/
@[solcore_law] theorem topic_law (bs : Evm.Bytes) (h : Heap) :
    CallOutcome (applyFunction p Topic.instantiation [] [.string bs]) h
      (.ok (RepBytes32.encode (Evm.hashBytes bs))) h.evm := by
  solcore_run Topic [RepBytes32.encode, nominalWord]

/-- The sender's balance covers the amount and the recipient's has room for it: both balances
move, and the `Transfer` log is appended. -/
theorem transfer_returns (sender to amount : Word) (s : Evm.State) (calledBy : Evm.caller s = sender)
    (slots : balanceSlot sender ≠ balanceSlot to) (bal : SubFits (balanceOf s sender) amount)
    (room : AddFits (balanceOf s to) amount) :
    Returns p (Transfer.body p) [] [addressValue to, uintValue amount] s (.bool true)
      (afterTransfer s sender to amount) := by
  subst sender
  apply returns_of_outcome
  intro h start
  subst s
  have distinct := Ne.symm slots
  simp only [balanceOf, balanceSlot] at distinct bal room
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, transferTopic, StdLaws.checkedResult,
    checkedState, guardedResult, guardedState, bal, room]

/-- A balance below the amount reverts with the custom error's four bytes. -/
theorem transfer_low (to amount : Word) (s : Evm.State) (low : balanceOf s (Evm.caller s) < amount) :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue amount] s (errorBytes insufficientBalance) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have lacks := Fin.not_le.mpr low
  simp only [balanceOf, balanceSlot] at lacks
  solcore_run Transfer [guardedResult, guardedState, insufficientBalance, lacks]

theorem share_returns (a b c : Word) (s : Evm.State) (fits : MulFits a b Word.maximum) (nonzero : c ≠ Word.zero) :
    Returns p (Share.body p) [] [uintValue a, uintValue b, uintValue c] s (uintValue ((a.mul b).udiv c)) s := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Share [StdLaws.checkedResult, checkedState, divCheckedResult, divCheckedState, fits, nonzero]

/-- A product above `2^256 - 1` reverts with `Panic(0x11)`. -/
theorem share_overflow (a b c : Word) (s : Evm.State) (over : ¬ MulFits a b Word.maximum) :
    Reverts p (Share.body p) [] [uintValue a, uintValue b, uintValue c] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Share [StdLaws.checkedResult, checkedState, over]

/-- A product that fits, divided by zero, reverts with `Panic(0x12)`. -/
theorem share_zero (a b c : Word) (s : Evm.State) (fits : MulFits a b Word.maximum) (zero : c = Word.zero) :
    Reverts p (Share.body p) [] [uintValue a, uintValue b, uintValue c] s (panicBytes divisionCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s zero
  solcore_run Share [StdLaws.checkedResult, checkedState, divCheckedResult, divCheckedState, fits]

end

#print axioms topic_law
#print axioms transfer_returns
#print axioms transfer_low
#print axioms share_returns
#print axioms share_overflow
#print axioms share_zero

end Solcore.Prove.StdProofsTest.Token
