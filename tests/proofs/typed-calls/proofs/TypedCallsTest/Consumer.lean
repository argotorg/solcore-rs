import StdProofs
import Sol.Main

/-! `Consumer` of `src/main.sol`, which calls an oracle through the interface `IOracle`, proved with
std's laws of a typed call (`StdProofs/External.lean`). The Lean library does not know the callee's
code: a CALL asks the state's outside, so each theorem whose method makes a CALL names the answer it
is about, `typedCallReply … = .success bs e`, and says what the method does with `bs`. A failed
answer, which the method passes on as its revert, is not covered here. -/

namespace Solcore.Prove.TypedCallsTest.Consumer
open StdLaws SourceSemantics Dynamic Eval
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

solcore_field Sol.Main.main.Consumer.contract["oracle"] as Oracle, oracleSlot
solcore_field Sol.Main.main.Consumer.contract["last"] as Last, lastSlot
solcore_prepare Sol.Main.main.Consumer.contract["setOracle"] as SetOracle
solcore_prepare Sol.Main.main.Consumer.contract["quote"] as Quote
solcore_prepare Sol.Main.main.Consumer.contract["record"] as Record
solcore_prepare Sol.Main.main.Consumer.contract["poke"] as Poke

/-! ## The interface

`IOracle(a)` makes a handle `Handle(a)` whose type argument is the interface's tag type, and the
handle's methods call `externalCall` (`price`) and `externalCallUnit` (`poke`) on `toAddress` of it.
std's `toAddress` at the handle's type and its impl at the tag type are prepared over this
contract's program (`in Sol.Main.program`), which declares the tag type. -/

local notation "tagTy" => TypeSystem.Ty.nominal Sol.Main.main.«IOracle$tag».id []
local notation "handleTy" => TypeSystem.Ty.nominal Sol.Std.external.Handle.id [tagTy]

solcore_prepare Sol.Main.main.IOracle.function.definition as MakeOracle
solcore_prepare Sol.Main.main.«impl#IOracle<Handle(IOracle$tag)>».price.definition as Price
solcore_prepare Sol.Main.main.«impl#IOracle<Handle(IOracle$tag)>».poke.definition as PokeOracle
solcore_prepare Sol.Std.external.toAddress.definition as HandleAddress in Sol.Main.program at [handleTy]
  with evidenceDictionary [implEvidence Sol.Std.external.«impl#ToAddress<Handle($0)>».signature [tagTy] []]
solcore_prepare Sol.Std.external.«impl#ToAddress<Handle($0)>».toAddress.definition as HandleTarget in Sol.Main.program
  at [tagTy]

/-- "price". -/
def priceName : Evm.Bytes := [112, 114, 105, 99, 101]
/-- "poke". -/
def pokeName : Evm.Bytes := [112, 111, 107, 101]

def oracleOf (s : Evm.State) : Word := s.storage oracleSlot
def lastOf (s : Evm.State) : Word := s.storage lastSlot

/-- The selectors `price(address)` and `poke()` as `selectorOf` computes them. -/
abbrev priceSelector : Word := typedSelector priceName FieldsAddress.bytes
abbrev pokeSelector : Word := typedSelector pokeName FieldsUnit.bytes

/-- The answer of the CALL `quote(asset, _)` and `record(asset)` make from `s`. -/
def priceReply (asset : Word) (s : Evm.State) : Evm.Answer :=
  typedCallReply (TypedArgsAddress.run asset) (oracleOf s) priceSelector s
/-- The state after it, the reply's first word read. -/
def afterPrice (asset : Word) (s : Evm.State) : Evm.State :=
  typedCallDecoded (TypedArgsAddress.run asset) (oracleOf s) priceSelector s
/-- The answer of the CALL `poke()` makes from `s`, and the state after it. -/
def pokeReply (s : Evm.State) : Evm.Answer := typedCallReply unitRun (oracleOf s) pokeSelector s
def afterPoke (s : Evm.State) : Evm.State := typedCallState unitRun (oracleOf s) pokeSelector s

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

/-- `setOracle(a)` stores `a`. -/
theorem setOracle_returns (a : Word) (s : Evm.State) :
    Returns p (SetOracle.body p) [] [addressValue a] s .unit (Evm.sstore oracleSlot a s) := by
  apply returns_of_outcome
  intro h start
  subst s
  solcore_run SetOracle

/-- `quote(asset, amount)` returns the oracle's price times `amount`, when the oracle returns at
least a word and the product fits. -/
theorem quote_returns (asset amount : Word) (s : Evm.State) (bs : Evm.Bytes) (e : Evm.Effects)
    (clean : AddressClean (oracleOf s))
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 228 + bs.length < wordModulus)
    (word : 32 ≤ bs.length) (answer : priceReply asset s = .success bs e)
    (fits : MulFits (Evm.wordOfBytes (bs.take 32)) amount Word.maximum) :
    Returns p (Quote.body p) [] [addressValue asset, uintValue amount] s
      (uintValue ((Evm.wordOfBytes (bs.take 32)).mul amount)) (afterPrice asset s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have call (cells : List Cell) (proxy : Value) := externalCallAddressUint_returns (p := p) (by solcore_extension)
    (oracleOf h.evm) asset priceName proxy ⟨cells, h.evm⟩ bs e low room word answer
  simp only [oracleOf, priceName] at clean call
  solcore_run Quote [Price, MakeOracle, HandleAddress, HandleTarget, guardedResult, guardedState, AddressClean,
    clean, fits, afterPrice, priceName, StdLaws.checkedResult, checkedState]

/-- `record(asset)` stores the oracle's price, when the oracle returns at least a word. -/
theorem record_returns (asset : Word) (s : Evm.State) (bs : Evm.Bytes) (e : Evm.Effects)
    (clean : AddressClean (oracleOf s))
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 228 + bs.length < wordModulus)
    (word : 32 ≤ bs.length) (answer : priceReply asset s = .success bs e) :
    Returns p (Record.body p) [] [addressValue asset] s .unit
      (Evm.sstore lastSlot (Evm.wordOfBytes (bs.take 32)) (afterPrice asset s)) := by
  apply returns_of_outcome
  intro h start
  subst s
  have call (cells : List Cell) (proxy : Value) := externalCallAddressUint_returns (p := p) (by solcore_extension)
    (oracleOf h.evm) asset priceName proxy ⟨cells, h.evm⟩ bs e low room word answer
  simp only [oracleOf, priceName] at clean call
  solcore_run Record [Price, MakeOracle, HandleAddress, HandleTarget, guardedResult, guardedState, AddressClean,
    clean, afterPrice, priceName]

/-- `poke()` returns when the oracle has code and its CALL succeeds. -/
theorem poke_returns (s : Evm.State) (bs : Evm.Bytes) (e : Evm.Effects)
    (clean : AddressClean (oracleOf s)) (code : Evm.extcodesize (oracleOf s) s ≠ Word.zero)
    (low : 96 ≤ (freePtr s).val) (room : (freePtr s).val + 164 + bs.length < wordModulus)
    (answer : pokeReply s = .success bs e) :
    Returns p (Poke.body p) [] [] s .unit (afterPoke s) := by
  apply returns_of_outcome
  intro h start
  subst s
  have call (cells : List Cell) := externalCallUnit_returns (p := p) (by solcore_extension)
    (oracleOf h.evm) pokeName ⟨cells, h.evm⟩ bs e code low room answer
  simp only [oracleOf, pokeName] at clean call
  solcore_run Poke [PokeOracle, MakeOracle, HandleAddress, HandleTarget, guardedResult, guardedState, AddressClean,
    clean, afterPoke, pokeName]

/-- `poke()` reverts with empty data when the oracle has no code. -/
theorem poke_noCode (s : Evm.State) (clean : AddressClean (oracleOf s))
    (none : Evm.extcodesize (oracleOf s) s = Word.zero) :
    Reverts p (Poke.body p) [] [] s [] := by
  apply reverts_of_found_fault
  intro h start
  subst s
  have call (cells : List Cell) := externalCallUnit_noCode (p := p) (by solcore_extension)
    (oracleOf h.evm) pokeName ⟨cells, h.evm⟩ none
  simp only [oracleOf, pokeName] at clean call
  solcore_run Poke [PokeOracle, MakeOracle, HandleAddress, HandleTarget, guardedResult, guardedState, AddressClean,
    clean, pokeName]
end

end Solcore.Prove.TypedCallsTest.Consumer
