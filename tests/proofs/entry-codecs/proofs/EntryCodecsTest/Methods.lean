import StdProofs
import Sol.Main

/-! The methods of `src/main.sol` as laws over any heap and as results by `solcore_project`.
The one-word methods return an argument (`mixed` its second, `six` its fifth, `pair` its tuple's
second). `Results` returns several words, including the old and new values of a field. Dispatch
calls an adapter for `pair`'s tuple parameter and for `wrapped`'s single tuple result. -/

open Solcore Solcore.Prove

namespace EntryCodecsTest
open StdLaws SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.Main.main.Words.contract["flag"] as RunFlag
solcore_prepare Sol.Main.main.Words.contract["b4"] as RunB4
solcore_prepare Sol.Main.main.Words.contract["b32"] as RunB32
solcore_prepare Sol.Main.main.UnsignedWidths.contract["u8"] as RunU8
solcore_prepare Sol.Main.main.UnsignedWidths.contract["u16"] as RunU16
solcore_prepare Sol.Main.main.UnsignedWidths.contract["u32"] as RunU32
solcore_prepare Sol.Main.main.UnsignedWidths.contract["u64"] as RunU64
solcore_prepare Sol.Main.main.UnsignedWidths.contract["u128"] as RunU128
solcore_prepare Sol.Main.main.SignedWidths.contract["i8"] as RunI8
solcore_prepare Sol.Main.main.SignedWidths.contract["i16"] as RunI16
solcore_prepare Sol.Main.main.SignedWidths.contract["i32"] as RunI32
solcore_prepare Sol.Main.main.SignedWidths.contract["i64"] as RunI64
solcore_prepare Sol.Main.main.SignedWidths.contract["i128"] as RunI128
solcore_prepare Sol.Main.main.Words.contract["i256"] as RunI256
solcore_prepare Sol.Main.main.Words.contract["who"] as RunWho
solcore_prepare Sol.Main.main.Mixed.contract["mixed"] as RunMixed
solcore_prepare Sol.Main.main.Mixed.contract["six"] as RunSix
solcore_prepare Sol.Main.main.Mixed.contract["pair"] as RunPair
-- `pair` takes a tuple: dispatch calls the compiler's adapter, which takes it in a `TupleValue`.
solcore_dispatch_adapter Sol.Main.main.Mixed.contract "pair" using RunPair as PairAdapter

solcore_field Sol.Main.main.Results.contract["saved"] as Saved, savedSlot
solcore_prepare Sol.Main.main.Results.contract["two"] as RunTwo
solcore_prepare Sol.Main.main.Results.contract["triple"] as RunTriple
solcore_prepare Sol.Main.main.Results.contract["exchange"] as RunExchange
solcore_prepare Sol.Main.main.Results.contract["wrapped"] as RunWrapped
solcore_dispatch_adapter Sol.Main.main.Results.contract "wrapped" using RunWrapped as WrappedAdapter

/-- `(bool, uint8)`, `pair`'s parameter, and its value in a `TupleValue`. -/
noncomputable abbrev flagU8Ty : TypeSystem.Ty := .product boolTy U8Decode.type
noncomputable abbrev flagU8Value (a : Bool) (w : Word) : Value :=
  tupleValue flagU8Ty (.product (.bool a) (u8Value w))

section
variable {p : Program} (ext : Sol.Main.program.Extends p)
include ext

theorem flag_law (b : Bool) (h : Heap) :
    CallOutcome (applyFunction p RunFlag.instantiation [] [.bool b]) h (.ok (.bool b)) h.evm := by
  solcore_run RunFlag

theorem flag_returns (b : Bool) (s : Evm.State) : Returns p (RunFlag.body p) [] [.bool b] s (.bool b) s := by
  solcore_project RunFlag [flag_law ext]

/-- `flag` at the constant `true`: a method theorem whose argument is not a variable. -/
theorem flag_true_law (h : Heap) :
    CallOutcome (applyFunction p RunFlag.instantiation [] [.bool true]) h (.ok (.bool true)) h.evm :=
  flag_law ext true h

theorem flag_true_returns (s : Evm.State) : Returns p (RunFlag.body p) [] [.bool true] s (.bool true) s :=
  flag_returns ext true s

theorem b4_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunB4.instantiation [] [bytes4Value w]) h (.ok (bytes4Value w)) h.evm := by
  solcore_run RunB4

theorem b4_returns (w : Word) (s : Evm.State) : Returns p (RunB4.body p) [] [bytes4Value w] s (bytes4Value w) s := by
  solcore_project RunB4 [b4_law ext]

theorem b32_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunB32.instantiation [] [bytes32Value w]) h (.ok (bytes32Value w)) h.evm := by
  solcore_run RunB32

theorem b32_returns (w : Word) (s : Evm.State) : Returns p (RunB32.body p) [] [bytes32Value w] s (bytes32Value w) s := by
  solcore_project RunB32 [b32_law ext]

theorem u8_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunU8.instantiation [] [u8Value w]) h (.ok (u8Value w)) h.evm := by
  solcore_run RunU8

theorem u8_returns (w : Word) (s : Evm.State) : Returns p (RunU8.body p) [] [u8Value w] s (u8Value w) s := by
  solcore_project RunU8 [u8_law ext]

theorem u16_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunU16.instantiation [] [u16Value w]) h (.ok (u16Value w)) h.evm := by
  solcore_run RunU16

theorem u16_returns (w : Word) (s : Evm.State) : Returns p (RunU16.body p) [] [u16Value w] s (u16Value w) s := by
  solcore_project RunU16 [u16_law ext]

theorem u32_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunU32.instantiation [] [u32Value w]) h (.ok (u32Value w)) h.evm := by
  solcore_run RunU32

theorem u32_returns (w : Word) (s : Evm.State) : Returns p (RunU32.body p) [] [u32Value w] s (u32Value w) s := by
  solcore_project RunU32 [u32_law ext]

theorem u64_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunU64.instantiation [] [u64Value w]) h (.ok (u64Value w)) h.evm := by
  solcore_run RunU64

theorem u64_returns (w : Word) (s : Evm.State) : Returns p (RunU64.body p) [] [u64Value w] s (u64Value w) s := by
  solcore_project RunU64 [u64_law ext]

theorem u128_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunU128.instantiation [] [u128Value w]) h (.ok (u128Value w)) h.evm := by
  solcore_run RunU128

theorem u128_returns (w : Word) (s : Evm.State) : Returns p (RunU128.body p) [] [u128Value w] s (u128Value w) s := by
  solcore_project RunU128 [u128_law ext]

theorem i8_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI8.instantiation [] [i8Value w]) h (.ok (i8Value w)) h.evm := by
  solcore_run RunI8

theorem i8_returns (w : Word) (s : Evm.State) : Returns p (RunI8.body p) [] [i8Value w] s (i8Value w) s := by
  solcore_project RunI8 [i8_law ext]

theorem i16_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI16.instantiation [] [i16Value w]) h (.ok (i16Value w)) h.evm := by
  solcore_run RunI16

theorem i16_returns (w : Word) (s : Evm.State) : Returns p (RunI16.body p) [] [i16Value w] s (i16Value w) s := by
  solcore_project RunI16 [i16_law ext]

theorem i32_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI32.instantiation [] [i32Value w]) h (.ok (i32Value w)) h.evm := by
  solcore_run RunI32

theorem i32_returns (w : Word) (s : Evm.State) : Returns p (RunI32.body p) [] [i32Value w] s (i32Value w) s := by
  solcore_project RunI32 [i32_law ext]

theorem i64_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI64.instantiation [] [i64Value w]) h (.ok (i64Value w)) h.evm := by
  solcore_run RunI64

theorem i64_returns (w : Word) (s : Evm.State) : Returns p (RunI64.body p) [] [i64Value w] s (i64Value w) s := by
  solcore_project RunI64 [i64_law ext]

theorem i128_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI128.instantiation [] [i128Value w]) h (.ok (i128Value w)) h.evm := by
  solcore_run RunI128

theorem i128_returns (w : Word) (s : Evm.State) : Returns p (RunI128.body p) [] [i128Value w] s (i128Value w) s := by
  solcore_project RunI128 [i128_law ext]

theorem i256_law (w : Word) (h : Heap) :
    CallOutcome (applyFunction p RunI256.instantiation [] [int256Value w]) h (.ok (int256Value w)) h.evm := by
  solcore_run RunI256

theorem i256_returns (w : Word) (s : Evm.State) : Returns p (RunI256.body p) [] [int256Value w] s (int256Value w) s := by
  solcore_project RunI256 [i256_law ext]

theorem who_law (a : Word) (h : Heap) :
    CallOutcome (applyFunction p RunWho.instantiation [] [addressValue a]) h (.ok (addressValue a)) h.evm := by
  solcore_run RunWho

theorem who_returns (a : Word) (s : Evm.State) : Returns p (RunWho.body p) [] [addressValue a] s (addressValue a) s := by
  solcore_project RunWho [who_law ext]

theorem mixed_law (a : Bool) (b c : Word) (h : Heap) :
    CallOutcome (applyFunction p RunMixed.instantiation [] [.bool a, uintValue b, i16Value c]) h (.ok (uintValue b)) h.evm := by
  solcore_run RunMixed

theorem mixed_returns (a : Bool) (b c : Word) (s : Evm.State) : Returns p (RunMixed.body p) [] [.bool a, uintValue b, i16Value c] s (uintValue b) s := by
  solcore_project RunMixed [mixed_law ext]

theorem six_law (a : Bool) (b c d e f : Word) (h : Heap) :
    CallOutcome (applyFunction p RunSix.instantiation [] [.bool a, u8Value b, addressValue c, bytes4Value d, i64Value e, uintValue f]) h (.ok (i64Value e)) h.evm := by
  solcore_run RunSix

theorem six_returns (a : Bool) (b c d e f : Word) (s : Evm.State) : Returns p (RunSix.body p) [] [.bool a, u8Value b, addressValue c, bytes4Value d, i64Value e, uintValue f] s (i64Value e) s := by
  solcore_project RunSix [six_law ext]

theorem pair_call (a : Bool) (w : Word) (h : Heap) :
    CallOutcome (invokeBody p (RunPair.body p) [] [.product (.bool a) (u8Value w)]) h (.ok (u8Value w)) h.evm := by
  solcore_run RunPair

theorem pairAdapter_law (a : Bool) (w : Word) (h : Heap) :
    CallOutcome (applyFunction p PairAdapter.instantiation PairAdapter.evidence
      [flagU8Value a w]) h (.ok (u8Value w)) h.evm :=
  PairAdapter.call ext _ h _ _ fun cells => pair_call ext a w ⟨cells, h.evm⟩

theorem pairAdapter_returns (a : Bool) (w : Word) (s : Evm.State) :
    Returns p (PairAdapter.body p) PairAdapter.evidence [flagU8Value a w] s
      (u8Value w) s :=
  PairAdapter.returns ext _ s _ s fun cells => pair_call ext a w ⟨cells, s⟩

theorem two_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p RunTwo.instantiation [] [uintValue x, uintValue y]) h
      (.ok (.product (uintValue x) (uintValue y))) h.evm := by
  solcore_run RunTwo

theorem two_returns (x y : Word) (s : Evm.State) :
    Returns p (RunTwo.body p) [] [uintValue x, uintValue y] s (.product (uintValue x) (uintValue y)) s := by
  solcore_project RunTwo [two_law ext]

theorem triple_law (a : Word) (b : Bool) (c : Word) (h : Heap) :
    CallOutcome (applyFunction p RunTriple.instantiation [] [addressValue a, .bool b, u8Value c]) h
      (.ok (.product (addressValue a) (.product (.bool b) (u8Value c)))) h.evm := by
  solcore_run RunTriple

theorem triple_returns (a : Word) (b : Bool) (c : Word) (s : Evm.State) :
    Returns p (RunTriple.body p) [] [addressValue a, .bool b, u8Value c] s
      (.product (addressValue a) (.product (.bool b) (u8Value c))) s := by
  solcore_project RunTriple [triple_law ext]

theorem exchange_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p RunExchange.instantiation [] [uintValue x]) h
      (.ok (.product (uintValue (h.evm.storage savedSlot)) (uintValue x))) (Evm.sstore savedSlot x h.evm) := by
  solcore_run RunExchange

theorem exchange_returns (x : Word) (s : Evm.State) :
    Returns p (RunExchange.body p) [] [uintValue x] s
      (.product (uintValue (s.storage savedSlot)) (uintValue x)) (Evm.sstore savedSlot x s) := by
  solcore_project RunExchange [exchange_law ext]

theorem wrapped_call (x y : Word) (h : Heap) :
    CallOutcome (invokeBody p (RunWrapped.body p) [] [uintValue x, uintValue y]) h
      (.ok (.product (uintValue y) (uintValue x))) h.evm := by
  solcore_run RunWrapped

theorem wrappedAdapter_law (x y : Word) (h : Heap) :
    CallOutcome (applyFunction p WrappedAdapter.instantiation WrappedAdapter.evidence
      [uintValue x, uintValue y]) h (.ok (uintPairValue y x)) h.evm :=
  WrappedAdapter.call ext _ _ h (.ok (.product (uintValue y) (uintValue x))) _
    fun cells => wrapped_call ext x y ⟨cells, h.evm⟩

theorem wrappedAdapter_returns (x y : Word) (s : Evm.State) :
    Returns p (WrappedAdapter.body p) WrappedAdapter.evidence [uintValue x, uintValue y] s (uintPairValue y x) s :=
  WrappedAdapter.returns ext _ _ s _ s fun cells => wrapped_call ext x y ⟨cells, s⟩

end

end EntryCodecsTest
