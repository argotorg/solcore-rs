import StdProofs
import Sol.Main

/-! mini-nft's MiniNFT, the modules `MiniNFT` and `option` of `Sol.Main`, proved with std's laws and
the laws `solcore_storage_derived` gives for the stored `Option<address>`. An entry of `owners` or
`approvals` is a tag word at the entry's slot, 0 for `None` and 1 for `Some`, and the address one
slot after it; a load reads a nonzero tag as `Some` and needs `AddressClean` of the address word, as
the derived load law asks. `approve` and `transfer` call the contract's own `ownerOf`, and
`transfer`'s approved path calls `option.sol`'s `contains`: both get laws here. A `require` writes
its message on the success path too. Each law and method theorem is one `solcore_run` with
definitions and facts, and `FreeMemory s 64` is the only memory premise. -/

namespace Solcore.Prove.MiniNftTest.MiniNFT
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)
open Tactic (implEvidence evidenceDictionary stringAllocation)

solcore_storage_derived Sol.Main.option.Option<address> as Opt

local notation "OptionAddress" => TypeSystem.Ty.application
  (TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration Sol.Main.option.Option.id)) addressTy

solcore_mapping uintTy OptionAddress using RepUint.member RepUint.encode as Entries in Sol.Main.program

solcore_field Sol.Main.MiniNFT.MiniNFT.contract["nextId"] as NextId, nextIdSlot
solcore_field Sol.Main.MiniNFT.MiniNFT.contract["owners"] as Owners, ownersSlot
solcore_field Sol.Main.MiniNFT.MiniNFT.contract["approvals"] as Approvals, approvalsSlot
solcore_field Sol.Main.MiniNFT.MiniNFT.contract["balances"] as Balances, balancesSlot
solcore_prepare Sol.Main.option.contains.definition as Contains at [addressTy]
  with evidenceDictionary [implEvidence Sol.Std.std.«impl#Eq<address>».signature [] []]
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["mint"] as Mint
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["ownerOf"] as OwnerOf
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["approve"] as Approve
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["transfer"] as Transfer
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["balanceOf"] as BalanceOf
solcore_prepare Sol.Main.MiniNFT.MiniNFT.contract["exists"] as Exists

/-- The next token id. -/
def nextIdOf (s : Evm.State) := s.storage nextIdSlot
/-- Token `id`'s entries: in `owners`, its tag word and owner word; in `approvals`, the same. -/
def ownerSlot (id : Word) := mapSlot ownersSlot id
def tagOf (s : Evm.State) (id : Word) := s.storage (ownerSlot id)
def ownerWord (s : Evm.State) (id : Word) := s.storage ((ownerSlot id).add (Word.ofNatModulo 1))
def approvalSlot (id : Word) := mapSlot approvalsSlot id
def approvalTag (s : Evm.State) (id : Word) := s.storage (approvalSlot id)
def approvedWord (s : Evm.State) (id : Word) := s.storage ((approvalSlot id).add (Word.ofNatModulo 1))
/-- An account's balance slot and balance. -/
def balanceSlot (account : Word) := mapSlot balancesSlot account
def balanceOf (s : Evm.State) (account : Word) := s.storage (balanceSlot account)

/-- "no such token". -/
def noSuchToken : Evm.Bytes := [110, 111, 32, 115, 117, 99, 104, 32, 116, 111, 107, 101, 110]
/-- "not the owner". -/
def notOwner : Evm.Bytes := [110, 111, 116, 32, 116, 104, 101, 32, 111, 119, 110, 101, 114]
/-- "not authorized". -/
def notAuthorized : Evm.Bytes := [110, 111, 116, 32, 97, 117, 116, 104, 111, 114, 105, 122, 101, 100]

/-- The state `ownerOf`'s revert leaves: "no such token" at the free pointer, over the owners hash. -/
def noTokenState (s : Evm.State) (id : Word) : Evm.State :=
  messageState (freePtr s) noSuchToken (stringAllocation noSuchToken (freePtr s) (hashMemory ownersSlot id s))

/-- A mint: `nextId` raised by one, then the owner entry `Some(caller)` at the old id, then the
caller's balance raised by one, over the caller's balance hash. -/
def afterMint (s : Evm.State) : Evm.State :=
  Evm.sstore (balanceSlot (Evm.caller s)) ((balanceOf s (Evm.caller s)).add (Word.ofNatModulo 1))
    (Evm.sstore ((ownerSlot (nextIdOf s)).add (Word.ofNatModulo 1)) (Evm.caller s)
      (Evm.sstore (ownerSlot (nextIdOf s)) (Word.ofNatModulo 1)
        (Evm.sstore nextIdSlot ((nextIdOf s).add (Word.ofNatModulo 1))
          (hashMemory balancesSlot (Evm.caller s) s))))

/-- An approval: "not the owner" allocated, over the approval entry `Some(to)`. -/
def afterApprove (s : Evm.State) (to id : Word) : Evm.State :=
  stringAllocation notOwner (freePtr s)
    (Evm.sstore ((approvalSlot id).add (Word.ofNatModulo 1)) to
      (Evm.sstore (approvalSlot id) (Word.ofNatModulo 1) (hashMemory approvalsSlot id s)))

/-- A transfer of token `id` to `to`, in the code's order: the approval cleared, the owner entry
`Some(to)`, the owner's balance lowered and `to`'s raised by one, over `to`'s balance hash, with
"not authorized" allocated. -/
def afterTransfer (s : Evm.State) (to id : Word) : Evm.State :=
  stringAllocation notAuthorized (freePtr s)
    (Evm.sstore (balanceSlot to) ((balanceOf s to).add (Word.ofNatModulo 1))
      (Evm.sstore (balanceSlot (ownerWord s id)) ((balanceOf s (ownerWord s id)).sub (Word.ofNatModulo 1))
        (Evm.sstore ((ownerSlot id).add (Word.ofNatModulo 1)) to
          (Evm.sstore (ownerSlot id) (Word.ofNatModulo 1)
            (Evm.sstore (approvalSlot id) Word.zero (hashMemory balancesSlot to s))))))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-! `option.sol`'s `contains` at `address`, and the internal calls to `ownerOf`. -/

@[solcore_law] theorem contains_some (a b : Word) (h : Heap) :
    CallOutcome (applyFunction p Contains.instantiation Contains.evidence [Opt.Some (addressValue a), addressValue b]) h
      (.ok (.bool (decide (a = b)))) h.evm := by
  solcore_run Contains

@[solcore_law] theorem contains_none (b : Word) (h : Heap) :
    CallOutcome (applyFunction p Contains.instantiation Contains.evidence [Opt.None, addressValue b]) h
      (.ok (.bool false)) h.evm := by
  solcore_run Contains

@[solcore_law] theorem ownerOf_call_some (id : Word) (h : Heap) (some : tagOf h.evm id ≠ Word.zero)
    (clean : AddressClean (ownerWord h.evm id)) :
    CallOutcome (applyFunction p OwnerOf.instantiation [] [uintValue id]) h
      (.ok (addressValue (ownerWord h.evm id))) (hashMemory ownersSlot id h.evm) := by
  simp only [tagOf, ownerWord, ownerSlot] at some clean ⊢
  solcore_run OwnerOf [guardedResult, guardedState, AddressClean, some, clean]

@[solcore_law] theorem ownerOf_call_none (id : Word) (h : Heap) (none : tagOf h.evm id = Word.zero)
    [FreeMemory h.evm 64] :
    CallOutcome (applyFunction p OwnerOf.instantiation [] [uintValue id]) h
      (.error (.fault (.halted (.revert noSuchToken)))) (noTokenState h.evm id) := by
  simp only [tagOf, ownerSlot] at none
  solcore_run OwnerOf [noTokenState, noSuchToken, none]

/-! The methods. -/

/-- `mint()` returns the old `nextId` when `nextId` and the caller's balance have room. -/
theorem mint_returns (s : Evm.State) (next : AddFits (nextIdOf s) (Word.ofNatModulo 1))
    (bal : AddFits (balanceOf s (Evm.caller s)) (Word.ofNatModulo 1))
    (apart0 : balanceSlot (Evm.caller s) ≠ nextIdSlot)
    (apart1 : balanceSlot (Evm.caller s) ≠ ownerSlot (nextIdOf s))
    (apart2 : balanceSlot (Evm.caller s) ≠ (ownerSlot (nextIdOf s)).add (Word.ofNatModulo 1)) :
    Returns p (Mint.body p) [] [] s (uintValue (nextIdOf s)) (afterMint s) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [nextIdOf, balanceOf, balanceSlot, ownerSlot] at next bal apart0 apart1 apart2
  solcore_run Mint [afterMint, nextIdOf, balanceOf, balanceSlot, ownerSlot, next, bal, apart0, apart1, apart2,
    StdLaws.checkedResult, checkedState, uint_constructed]

/-- `mint()` reverts with the arithmetic panic when `nextId` has no room. -/
theorem mint_next_overflow (s : Evm.State) (over : ¬ AddFits (nextIdOf s) (Word.ofNatModulo 1)) :
    Reverts p (Mint.body p) [] [] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [nextIdOf] at over
  solcore_run Mint [over, StdLaws.checkedResult, checkedState, uint_constructed]

/-- `mint()` reverts with the arithmetic panic when the caller's balance has no room. -/
theorem mint_balance_overflow (s : Evm.State) (next : AddFits (nextIdOf s) (Word.ofNatModulo 1))
    (over : ¬ AddFits (balanceOf s (Evm.caller s)) (Word.ofNatModulo 1))
    (apart0 : balanceSlot (Evm.caller s) ≠ nextIdSlot)
    (apart1 : balanceSlot (Evm.caller s) ≠ ownerSlot (nextIdOf s))
    (apart2 : balanceSlot (Evm.caller s) ≠ (ownerSlot (nextIdOf s)).add (Word.ofNatModulo 1)) :
    Reverts p (Mint.body p) [] [] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [nextIdOf, balanceOf, balanceSlot, ownerSlot] at next over apart0 apart1 apart2
  solcore_run Mint [next, over, apart0, apart1, apart2, StdLaws.checkedResult, checkedState, uint_constructed]

/-- `ownerOf(id)` returns the owner of an entry `Some(owner)`. -/
theorem ownerOf_returns (id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) :
    Returns p (OwnerOf.body p) [] [uintValue id] s (addressValue (ownerWord s id)) (hashMemory ownersSlot id s) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [tagOf, ownerWord, ownerSlot] at some clean ⊢
  solcore_run OwnerOf [guardedResult, guardedState, AddressClean, some, clean]

/-- `ownerOf(id)` reverts with "no such token" at an entry `None`, tag word 0. -/
theorem ownerOf_none (id : Word) (s : Evm.State) (none : tagOf s id = Word.zero) [FreeMemory s 64] :
    Reverts p (OwnerOf.body p) [] [uintValue id] s noSuchToken := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [tagOf, ownerSlot] at none
  solcore_run OwnerOf [none]

/-- The owner's `approve(to, id)` sets the approval entry to `Some(to)`. -/
theorem approve_owner (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (owner : Evm.caller s = ownerWord s id) [FreeMemory s 64] :
    Returns p (Approve.body p) [] [addressValue to, uintValue id] s .unit (afterApprove s to id) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run Approve [afterApprove, approvalSlot, some, clean, owner]

/-- Anyone else's `approve` reverts with "not the owner". -/
theorem approve_other (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (other : Evm.caller s ≠ ownerWord s id) [FreeMemory s 64] :
    Reverts p (Approve.body p) [] [addressValue to, uintValue id] s notOwner := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Approve [some, clean, other]

/-- `approve` of a missing token reverts with "no such token". -/
theorem approve_none (to id : Word) (s : Evm.State) (none : tagOf s id = Word.zero) [FreeMemory s 64] :
    Reverts p (Approve.body p) [] [addressValue to, uintValue id] s noSuchToken := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Approve [none]

/-- The owner's `transfer(to, id)`, with the owner's balance above 0, `to`'s with room, and the two
balance slots apart from each other and from the entries written before them. -/
theorem transfer_owner (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (owner : Evm.caller s = ownerWord s id) [FreeMemory s 64]
    (low : SubFits (balanceOf s (ownerWord s id)) (Word.ofNatModulo 1))
    (high : AddFits (balanceOf s to) (Word.ofNatModulo 1))
    (a0 : balanceSlot (ownerWord s id) ≠ approvalSlot id)
    (a1 : balanceSlot (ownerWord s id) ≠ ownerSlot id)
    (a2 : balanceSlot (ownerWord s id) ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b0 : balanceSlot to ≠ approvalSlot id)
    (b1 : balanceSlot to ≠ ownerSlot id)
    (b2 : balanceSlot to ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b3 : balanceSlot to ≠ balanceSlot (ownerWord s id)) :
    Returns p (Transfer.body p) [] [addressValue to, uintValue id] s .unit (afterTransfer s to id) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, approvalSlot, ownerSlot] at low high a0 a1 a2 b0 b1 b2 b3
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, approvalSlot, ownerSlot, some, clean, owner,
    low, high, a0, a1, a2, b0, b1, b2, b3, StdLaws.checkedResult, checkedState, uint_constructed]

/-- An approved caller's `transfer(to, id)`, through `contains`, under the owner path's balance
premises. The approval's address word is the caller's, clean by std's `caller_clean`. -/
theorem transfer_approved (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (other : Evm.caller s ≠ ownerWord s id)
    (approved : approvalTag s id ≠ Word.zero) (caller : approvedWord s id = Evm.caller s) [FreeMemory s 64]
    (low : SubFits (balanceOf s (ownerWord s id)) (Word.ofNatModulo 1))
    (high : AddFits (balanceOf s to) (Word.ofNatModulo 1))
    (a0 : balanceSlot (ownerWord s id) ≠ approvalSlot id)
    (a1 : balanceSlot (ownerWord s id) ≠ ownerSlot id)
    (a2 : balanceSlot (ownerWord s id) ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b0 : balanceSlot to ≠ approvalSlot id)
    (b1 : balanceSlot to ≠ ownerSlot id)
    (b2 : balanceSlot to ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b3 : balanceSlot to ≠ balanceSlot (ownerWord s id)) :
    Returns p (Transfer.body p) [] [addressValue to, uintValue id] s .unit (afterTransfer s to id) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [approvalTag, approvedWord, approvalSlot] at approved caller
  simp only [balanceOf, balanceSlot, approvalSlot, ownerSlot] at low high a0 a1 a2 b0 b1 b2 b3
  solcore_run Transfer [afterTransfer, balanceOf, balanceSlot, approvalSlot, ownerSlot, some, clean, other,
    guardedResult, guardedState, AddressClean, caller_clean, approved, caller, low, high, a0, a1, a2, b0, b1, b2,
    b3, StdLaws.checkedResult, checkedState, uint_constructed]

/-- Anyone but the owner reverts `transfer` with "not authorized" when the approval entry is `None`. -/
theorem transfer_unapproved (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (other : Evm.caller s ≠ ownerWord s id)
    (none : approvalTag s id = Word.zero) [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue id] s notAuthorized := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [approvalTag, approvalSlot] at none
  solcore_run Transfer [some, clean, other, none]

/-- Anyone but the owner reverts `transfer` with "not authorized" when the approval entry is another
address. -/
theorem transfer_approved_other (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (other : Evm.caller s ≠ ownerWord s id)
    (approved : approvalTag s id ≠ Word.zero) (approvedClean : AddressClean (approvedWord s id))
    (another : approvedWord s id ≠ Evm.caller s) [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue id] s notAuthorized := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [approvalTag, approvedWord, approvalSlot] at approved approvedClean another
  solcore_run Transfer [some, clean, other, guardedResult, guardedState, AddressClean, approved, approvedClean,
    another]

/-- `transfer` of a missing token reverts with "no such token". -/
theorem transfer_none (to id : Word) (s : Evm.State) (none : tagOf s id = Word.zero) [FreeMemory s 64] :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue id] s noSuchToken := by
  apply reverts_of_found_fault
  intro h start
  subst s
  solcore_run Transfer [none]

/-- The owner's `transfer` reverts with the arithmetic panic when the owner's balance is 0. -/
theorem transfer_underflow (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (owner : Evm.caller s = ownerWord s id) [FreeMemory s 64]
    (low : ¬ SubFits (balanceOf s (ownerWord s id)) (Word.ofNatModulo 1))
    (a0 : balanceSlot (ownerWord s id) ≠ approvalSlot id)
    (a1 : balanceSlot (ownerWord s id) ≠ ownerSlot id)
    (a2 : balanceSlot (ownerWord s id) ≠ (ownerSlot id).add (Word.ofNatModulo 1)) :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue id] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, approvalSlot, ownerSlot] at low a0 a1 a2
  solcore_run Transfer [some, clean, owner, low, a0, a1, a2, StdLaws.checkedResult, checkedState,
    uint_constructed]

/-- The owner's `transfer` reverts with the arithmetic panic when `to`'s balance has no room. -/
theorem transfer_overflow (to id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) (owner : Evm.caller s = ownerWord s id) [FreeMemory s 64]
    (low : SubFits (balanceOf s (ownerWord s id)) (Word.ofNatModulo 1))
    (high : ¬ AddFits (balanceOf s to) (Word.ofNatModulo 1))
    (a0 : balanceSlot (ownerWord s id) ≠ approvalSlot id)
    (a1 : balanceSlot (ownerWord s id) ≠ ownerSlot id)
    (a2 : balanceSlot (ownerWord s id) ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b0 : balanceSlot to ≠ approvalSlot id)
    (b1 : balanceSlot to ≠ ownerSlot id)
    (b2 : balanceSlot to ≠ (ownerSlot id).add (Word.ofNatModulo 1))
    (b3 : balanceSlot to ≠ balanceSlot (ownerWord s id)) :
    Reverts p (Transfer.body p) [] [addressValue to, uintValue id] s (panicBytes arithmeticCode) := by
  apply reverts_of_found_fault
  intro h start
  subst s
  simp only [balanceOf, balanceSlot, approvalSlot, ownerSlot] at low high a0 a1 a2 b0 b1 b2 b3
  solcore_run Transfer [some, clean, owner, low, high, a0, a1, a2, b0, b1, b2, b3, StdLaws.checkedResult,
    checkedState, uint_constructed]

/-- `balanceOf(who)` returns the stored balance. -/
theorem balanceOf_returns (who : Word) (s : Evm.State) :
    Returns p (BalanceOf.body p) [] [addressValue who] s (uintValue (balanceOf s who))
      (hashMemory balancesSlot who s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run BalanceOf [balanceOf, balanceSlot]

/-- `exists(id)` returns `true` at an entry `Some`. -/
theorem exists_some (id : Word) (s : Evm.State) (some : tagOf s id ≠ Word.zero)
    (clean : AddressClean (ownerWord s id)) :
    Returns p (Exists.body p) [] [uintValue id] s (.bool true) (hashMemory ownersSlot id s) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [tagOf, ownerWord, ownerSlot] at some clean
  solcore_run Exists [guardedResult, guardedState, AddressClean, some, clean]

/-- `exists(id)` returns `false` at an entry `None`, tag word 0. -/
theorem exists_none (id : Word) (s : Evm.State) (none : tagOf s id = Word.zero) :
    Returns p (Exists.body p) [] [uintValue id] s (.bool false) (hashMemory ownersSlot id s) := by
  apply returns_of_outcome
  intro h start
  subst s
  simp only [tagOf, ownerSlot] at none
  solcore_run Exists [none]

end

#print axioms contains_some
#print axioms contains_none
#print axioms ownerOf_call_some
#print axioms ownerOf_call_none
#print axioms mint_returns
#print axioms mint_next_overflow
#print axioms mint_balance_overflow
#print axioms ownerOf_returns
#print axioms ownerOf_none
#print axioms approve_owner
#print axioms approve_other
#print axioms approve_none
#print axioms transfer_owner
#print axioms transfer_approved
#print axioms transfer_unapproved
#print axioms transfer_approved_other
#print axioms transfer_none
#print axioms transfer_underflow
#print axioms transfer_overflow
#print axioms balanceOf_returns
#print axioms exists_some
#print axioms exists_none

end Solcore.Prove.MiniNftTest.MiniNFT
