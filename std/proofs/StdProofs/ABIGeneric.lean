import StdProofs.ABI.Attribs
import StdProofs.ABI.Encode
import StdProofs.ABI.Pairs
import StdProofs.Memory
import StdProofs.Reps
import StdProofs.DispatchSignatures
import Solcore.Prove.Project.Entry.Prepare

/-! ABIGeneric's bodies, a one-constructor type's derived ABI impls, and dispatch's `TupleValue` ABI
impls.

`abiSumReader` at the calldata reader. The default `ABIAttribs` through `Generic` is a node of
`Attribs` (`solcore_abi_attribs_generic`). The default `ABIEncode.encodeInto`, `encode` and
`decode` through `Generic`, and `TupleValue`'s `encodeInto` and `decode` through `ABITuple`, are
commands whose laws take the laws of the bodies they call as premises: `Generic.from` or
`Generic.to`, and the representation's or `ABITuple`'s encoder or decoder. Each command takes an
optional `in <program>`: a project whose own instance is among its nodes (its `Generic` impl, a
branch type) names its program, and the laws then extend that program. A one-constructor type's
derived `ABIAttribs`, `ABIEncode` and `ABIDecode` are `ABITuple<rep>`'s, by the `…_derived`
commands. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

open Solcore.Prove.Project.Entry (field)

/-- The program a command's bodies are prepared in and its laws extend: `in <program>`, or std's.
A project whose own instance (a `Generic` impl, a branch type) is among the command's nodes names
its program, as `solcore_word_rep … in` does. -/
private def baseOf (base : Option Ident) : Ident := base.getD (mkIdent ``Sol.Std.program)

/-! `abiSumReader` at the calldata reader: a static sum starts at the head, a dynamic sum where its
head word points. -/

solcore_prepare Sol.Std.ABIGeneric.abiSumReader.definition as SumReader at [calldataReaderTy]
  with evidenceDictionary [readerMember]

section
variable {p : Program} (ext : Sol.Std.program.Extends p)
include ext

@[solcore_law] theorem SumReader.static (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (SumReader.body p) SumReader.evidence [calldataReader ptr, .word off, .bool true]) h
      (.ok (calldataReader (ptr.add off))) h.evm := by
  have step (cells : List Cell) := reader_advance ext ptr off ⟨cells, h.evm⟩ bound
  solcore_run SumReader

@[solcore_law] theorem SumReader.dynamic (ptr off : Word) (h : Heap)
    (bound : ptr.val + off.val ≤ (Evm.calldatasize h.evm).val)
    (head : (ptr.add off).val + 32 ≤ (Evm.calldatasize h.evm).val)
    (body : ptr.val + (Evm.calldataload (ptr.add off) h.evm).val ≤ (Evm.calldatasize h.evm).val) :
    CallOutcome (invokeBody p (SumReader.body p) SumReader.evidence [calldataReader ptr, .word off, .bool false]) h
      (.ok (calldataReader (ptr.add (Evm.calldataload (ptr.add off) h.evm)))) h.evm := by
  have step (cells : List Cell) := reader_advance ext ptr off ⟨cells, h.evm⟩ bound
  have get (cells : List Cell) := reader_read ext (ptr.add off) ⟨cells, h.evm⟩ head
  have start (cells : List Cell) := reader_advance ext ptr _ ⟨cells, h.evm⟩ body
  solcore_run SumReader

end

/-! The default `ABIAttribs<a>` through `Generic<a, rep>`: `rep`'s attributes. A `Generic` node `G`
names its type `G.type` and its evidence `G.member`; `R` is `rep`'s attribs node. -/

syntax "solcore_abi_attribs_generic " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_attribs_generic $g:ident $r:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(field g `type), $(field r `type)])
    let children ← `([$(field g `member), $(field r `member)])
    elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $(field g `type)))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
      implEvidence Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».signature $types $children))
    elabCommand (← `(abbrev $(field label `width) : Word := $(field r `width)))
    elabCommand (← `(abbrev $(field label `static) : Bool := $(field r `static)))
    elabCommand (← `(solcore_derive Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».headSize.definition as $(field label `Head) in $base
      at $types with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.word $(field label `width))) leaving id))
    elabCommand (← `(solcore_derive Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».isStatic.definition as $(field label `Static) in $base
      at $types with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.bool $(field label `static))) leaving id))

/-! The default `ABIEncode<a>.encodeInto` and `encode` through `Generic<a, rep>`: `rep`'s encoder at
`Generic.from(x)`. `G` is a `Generic` node with its `From` body, `R` `rep`'s attribs node and `E`
`rep`'s encoder (`E.member`, `E.body`, `E.evidence`). -/

syntax "solcore_abi_encode_generic " ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_generic $g:ident $r:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(field g `type), $(field r `type)])
    let children ← `([$(field g `member), $(field r `member), $(field e `member)])
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
      implEvidence Sol.Std.ABIGeneric.«impl#ABIEncode<$0>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<$0>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.encode.definition as $(field label `Encode) in $base
      at $types with evidenceDictionary $children))
    for (body, law) in [(label, field label `law), (field label `Encode, field label `Encode.law)] do
      elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p)
          (x rep tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
          (fromRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `From.body) p) $(field g `From.evidence) [x])
            ⟨cells, h.evm⟩ (.ok rep) h.evm)
          (encodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field e `body) p) $(field e `evidence)
            [rep, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
          CallOutcome (invokeBody p ($(field body `body) p) $(field body `evidence) [x, .word base, .word off, tail]) h
            (.ok r) σ := by
        solcore_run $body:ident))
    -- `encode` as a caller's run meets it: the function applied at its instantiation.
    elabCommand (← `(theorem $(field label `Encode.call) {p : Program} (ext : Program.Extends $base p)
        (x rep tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (fromRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `From.body) p) $(field g `From.evidence) [x])
          ⟨cells, h.evm⟩ (.ok rep) h.evm)
        (encodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field e `body) p) $(field e `evidence)
          [rep, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
        CallOutcome (applyFunction p $(field label `Encode.instantiation) $(field label `Encode.evidence)
          [x, .word base, .word off, tail]) h (.ok r) σ := by
      rw [applyFunction_of_instance ($(field label `Encode.instance_eq) p ext)]
      exact $(field label `Encode.law) ext x rep tail r base off h σ fromRep encodeRep))

/-! `decode` through `Generic<a, rep>` at the calldata reader: `Generic.to` of `rep`'s decoding. `D`
is `rep`'s decoder node (`D.type`, `D.member`, `D.body`, `D.evidence`). -/

syntax "solcore_abi_decode_generic " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_decode_generic $g:ident $d:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(field g `type), $(field d `type), calldataReaderTy])
    let children ← `([$(field g `member), readerMember, $(field d `member)])
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.decode.definition as $label in $base
      at $types with evidenceDictionary $children))
    elabCommand (← `(theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (rep x : Value) (h : Heap) (σ : Evm.State)
        (decodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field d `body) p) $(field d `evidence)
          [decoderValue $(field d `type) ptr, .word off]) ⟨cells, h.evm⟩ (.ok rep) σ)
        (toX : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `To.body) p) $(field g `To.evidence) [rep])
          ⟨cells, σ⟩ (.ok x) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $(field g `type) ptr, .word off]) h
          (.ok x) σ := by
      simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at decodeRep
      solcore_run $label:ident [decoderValue]))
    -- `decode` as a caller's run meets it: the function applied at its instantiation.
    elabCommand (← `(theorem $(field label `call) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (rep x : Value) (h : Heap) (σ : Evm.State)
        (decodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field d `body) p) $(field d `evidence)
          [decoderValue $(field d `type) ptr, .word off]) ⟨cells, h.evm⟩ (.ok rep) σ)
        (toX : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `To.body) p) $(field g `To.evidence) [rep])
          ⟨cells, σ⟩ (.ok x) σ) :
        CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence)
          [decoderValue $(field g `type) ptr, .word off]) h (.ok x) σ := by
      rw [applyFunction_of_instance ($(field label `instance_eq) p ext)]
      exact $(field label `law) ext ptr off rep x h σ decodeRep toX))

/-! A one-constructor data type `X`'s derived `ABIAttribs`, `ABIEncode` and `ABIDecode`
(`X.impl#AbiAttribs`, `X.impl#AbiEncode`, `X.impl#AbiDecode`, which the compiler derives): an ABI
tuple of its fields, as a Solidity struct. Each body calls `ABITuple<rep>`'s impl at the dictionary
the compiler wrote, `rep` being the type's `Generic` representation, so each command takes
`ABITuple<rep>`'s nodes: its attribs node (`solcore_abi_attribs_tuple`), its encode node and
`rep`'s (`solcore_abi_encode_tuple`), or its decode node at the calldata reader
(`solcore_abi_decode_tuple`). `G` is `X`'s `Generic` node (`solcore_generic`), whose `From` and `To`
bodies the encode and decode laws take as premises. `at ts` gives `X`'s type arguments (none by
default). A sum or an enumeration keeps the tagged form (`ABI/Variants`). -/

/-- `X` at its type arguments, as a body spells it, and the arguments as a list. -/
private def derivedType (x : Ident) (types : Option Term) : CommandElabM (Term × Term) := do
  let head ← `(TypeSystem.Ty.constructor (TypeSystem.TypeConstructorId.declaration $(field x `id)))
  let some ts := types | return (head, ← `([]))
  match ts with
  | `([$args,*]) =>
    return (← args.getElems.foldlM (fun acc a => `(TypeSystem.Ty.application $acc $a)) head, ts)
  | _ => throwErrorAt ts "expected a list of type arguments"

/-- `X`'s derived `ABIAttribs`: `ABITuple<rep>`'s, from its attribs node `T`. `L.Head.law` and
`L.Static.law` give `headSize` and `isStatic`. -/
syntax "solcore_abi_attribs_derived " ident (" at " term)? " using " ident " as " ident (" in " ident)? : command
/-- `X`'s derived `ABIEncode.encodeInto`: `ABITuple<rep>`'s at `ABITuple(Generic.from(x))`, from
`rep`'s encode node `A` and `ABITuple<rep>`'s `T`. `L.law` takes `Generic.from`'s outcome as a
premise, and writes what `T` writes. -/
syntax "solcore_abi_encode_derived " ident (" at " term)? " from " ident " using " ident ident " as " ident
  (" in " ident)? : command
/-- `X`'s derived `ABIDecode.decode` at the calldata reader: `Generic.to` of `ABITuple<rep>`'s
decoding, from its decode node `D`. `L.law` takes `D`'s and `Generic.to`'s outcomes as premises. -/
syntax "solcore_abi_decode_derived " ident (" at " term)? " from " ident " using " ident " as " ident
  (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_attribs_derived $x $[at $types]? using $t as $label $[in $base]?) => do
    let base := baseOf base
    let (ty, ts) ← derivedType x types
    let impl := field x `«impl#AbiAttribs»
    elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $ty))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := implEvidence $(field impl `signature) $ts []))
    elabCommand (← `(abbrev $(field label `width) : Word := $(field t `width)))
    elabCommand (← `(abbrev $(field label `static) : Bool := $(field t `static)))
    elabCommand (← `(solcore_derive $(field impl `headSize.definition) as $(field label `Head) in $base
      at $ts with evidenceDictionary []
      | (proxy : Value) => [proxy] yields (.ok (.word $(field label `width))) leaving id))
    elabCommand (← `(solcore_derive $(field impl `isStatic.definition) as $(field label `Static) in $base
      at $ts with evidenceDictionary []
      | (proxy : Value) => [proxy] yields (.ok (.bool $(field label `static))) leaving id))
  | `(solcore_abi_encode_derived $x $[at $types]? from $g using $a $t as $label $[in $base]?) => do
    let base := baseOf base
    let (ty, ts) ← derivedType x types
    let impl := field x `«impl#AbiEncode»
    elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $ty))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence := implEvidence $(field impl `signature) $ts []))
    elabCommand (← `(solcore_prepare $(field impl `encodeInto.definition) as $label in $base
      at $ts with evidenceDictionary []))
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (v : Value) (x : $(field t `Val)) (b off tail : Word) (h : Heap) (fits : $(field t `fits) x b off tail h.evm)
        (fromRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `From.body) p) $(field g `From.evidence) [v])
          ⟨cells, h.evm⟩ (.ok ($(field a `value) x)) h.evm) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [v, .word b, .word off, .word tail]) h
          (.ok (.word ($(field t `run) x b off tail h.evm).1)) ($(field t `run) x b off tail h.evm).2 := by
      have tuple (cells : List Cell) := @$(field t `law) p (by solcore_extension) x b off tail ⟨cells, h.evm⟩ fits
      simp only [$(field t `value):ident, abiTupleValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany,
        List.foldl_cons, List.foldl_nil] at tuple
      solcore_run $label:ident [abiTupleValue]))
  | `(solcore_abi_decode_derived $x $[at $types]? from $g using $d as $label $[in $base]?) => do
    let base := baseOf base
    let (ty, ts) ← derivedType x types
    let some tsLit := (match ts with | `([$args,*]) => some args.getElems | _ => none)
      | throwErrorAt x "expected a list of type arguments"
    let impl := field x `«impl#AbiDecode»
    elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty := $ty))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
      implEvidence $(field impl `signature) [$(tsLit.push (← `(calldataReaderTy))),*] [readerMember]))
    elabCommand (← `(solcore_prepare $(field impl `decode.definition) as $label in $base
      at [$(tsLit.push (← `(calldataReaderTy))),*] with evidenceDictionary [readerMember]))
    elabCommand (← `(@[solcore_law] theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (rep x : Value) (h : Heap) (σ : Evm.State)
        (decodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field d `body) p) $(field d `evidence)
          [decoderValue $(field d `type) ptr, .word off]) ⟨cells, h.evm⟩ (.ok rep) σ)
        (toX : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field g `To.body) p) $(field g `To.evidence) [rep])
          ⟨cells, σ⟩ (.ok x) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [decoderValue $(field label `type) ptr, .word off]) h (.ok x) σ := by
      simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at decodeRep
      solcore_run $label:ident [decoderValue]))

/-! dispatch's `TupleValue<t>`: `encodeInto` is `ABITuple<t>`'s, and `decode` wraps `ABITuple<t>`'s
decoding. `A` is `t`'s attribs node, `E` its encoder and `D` its decoder; `L.Tuple` is the
`ABITuple<t>` body whose law the command's law takes as a premise. -/

syntax "solcore_abi_tuple_value_encode " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple_value_encode $a:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let ty := field a `type
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto.definition as $(field label `Tuple) in $base
      at [$ty] with evidenceDictionary [$(field e `member), $(field a `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto.definition as $label in $base
      at [$ty] with evidenceDictionary [$(field a `member), $(field e `member)]))
    elabCommand (← `(theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (v tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (tuple : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field label `Tuple.body) p) $(field label `Tuple.evidence)
          [abiTupleValue $ty v, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [tupleValue $ty v, .word base, .word off, tail]) h
          (.ok r) σ := by
      simp only [abiTupleValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at tuple
      solcore_run $label:ident [tupleValue]))

syntax "solcore_abi_tuple_value_decode " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple_value_decode $a:ident $d:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let ty := field a `type
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABITuple($1),$0),$2>».decode.definition as $(field label `Tuple) in $base
      at [calldataReaderTy, $ty, $ty] with evidenceDictionary [readerMember, $(field d `member), $(field a `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».decode.definition
      as $label in $base at [$ty, calldataReaderTy] with evidenceDictionary [readerMember, $(field a `member), $(field d `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.getReader.definition as $(field label `Reader) in $base
      at [TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$ty], calldataReaderTy]))
    elabCommand (← `(theorem $(field label `law) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
        (tuple : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field label `Tuple.body) p) $(field label `Tuple.evidence)
          [decoderValue (TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [$ty]) ptr, .word off]) ⟨cells, h.evm⟩ (.ok v) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
            [decoderValue (TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$ty]) ptr, .word off]) h
          (.ok (tupleValue $ty v)) σ := by
      simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at tuple
      solcore_run $label:ident [$(field label `Reader):ident, decoderValue, tupleValue]))

/-- A `TupleValue`'s outcome: its `ABITuple`'s, the value wrapped. -/
noncomputable def tupleValueRead (ty : TypeSystem.Ty) (rt : DecodeRead) : DecodeRead := fun s ptr off =>
  match rt s ptr off with
  | (.ok v, t) => (.ok (tupleValue ty v), t)
  | (.error e, t) => (.error e, t)

/-- `solcore_abi_decode_tuple_value A D reading T as L`: dispatch's `TupleValue<t>` decode as a decode
node (`ABI/Decode`), where `A` and `D` are `t`'s attribs and decode nodes and `T` the decode node of
`ABITuple<t>`, which the body calls: `L.type`, `L.member`, and `L.read`, `L.fits`, `L.reads`. -/
elab "solcore_abi_decode_tuple_value " a:ident d:ident &" reading " tuple:ident " as " label:ident : command => do
  -- The content's type as its decode node spells it: the body's calls carry the loaded types, and an
  -- attribs node's spelling (`TypeSystem.Ty.string`) would not match them.
  let ty := field d `type
  let children ← `([readerMember, $(field a `member), $(field d `member)])
  -- `TupleValue(ty)` applied, as the run's calls spell it (a pair's law at this node matches it).
  elabCommand (← `(solcore_data $(field label `type) : TypeSystem.Ty :=
    TypeSystem.Ty.application (TypeSystem.Ty.constructor
      (TypeSystem.TypeConstructorId.declaration Sol.Std.dispatch.TupleValue.id)) $ty))
  elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
    implEvidence Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».signature
      [$ty, calldataReaderTy] $children))
  elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».decode.definition
    as $label at [$ty, calldataReaderTy] with evidenceDictionary $children))
  elabCommand (← `(solcore_prepare Sol.Std.std.getReader.definition as $(field label `Reader)
    at [TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$ty], calldataReaderTy]))
  elabCommand (← `(noncomputable def $(field label `read) : DecodeRead := tupleValueRead $ty $(field tuple `read)))
  elabCommand (← `(def $(field label `fits) : Evm.State → Word → Word → Prop := $(field tuple `fits)))
  elabCommand (← `(@[solcore_law] theorem $(field label `reads) {p : Program} (ext : Sol.Std.program.Extends p)
      (ptr off : Word) (h : Heap) (fits : $(field label `fits) h.evm ptr off) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence) [decoderValue $(field label `type) ptr, .word off]) h
        ($(field label `read) h.evm ptr off).1 ($(field label `read) h.evm ptr off).2 := by
    show CallOutcome _ _ (tupleValueRead $ty $(field tuple `read) h.evm ptr off).1
      (tupleValueRead $ty $(field tuple `read) h.evm ptr off).2
    have inner (cells : List Cell) := $(field tuple `reads) ext ptr off ⟨cells, h.evm⟩ fits
    rcases e : $(field tuple `read) h.evm ptr off with ⟨_ | x, t⟩
    · first
      | decode_never_fails e
      | simp only [e] at inner
        simp only [tupleValueRead, e]
        decoder_types
        solcore_run $label:ident [$(field label `Reader):ident, decoderValue, tupleValue]
    · simp only [e] at inner
      simp only [tupleValueRead, e]
      decoder_types
      solcore_run $label:ident [$(field label `Reader):ident, decoderValue, tupleValue]))

/-! The structural `sum<f, g>` encoder and decoder, and `encodeVariant`. `F` and `G` are the branches'
attribs nodes, `EF` and `EG` their encoders, `DF` and `DG` their decoders, and `S` the sum's attribs
node (`solcore_abi_attribs_sum F G`). A static sum writes its tag at the head and the branch after
it, and clears the head words the branch leaves unused; a dynamic sum writes an offset at the head
and the same body at `tail`. Each law takes the branch's encoder or decoder law as a premise, at the
state the body reaches when it calls it. -/

/-- `32 + headSize`: the head words a branch uses, its tag included. -/
abbrev usedHead (width : Word) : Word := (Word.ofNatModulo 32).add width

/-- A dynamic sum's inline body: the tag and the wider branch head. -/
abbrev innerHead (f g : Word) : Word := (Word.ofNatModulo 32).add (if f > g then f else g)

/-- The state before a static sum's branch is encoded: the tag, then the unused head words zeroed. -/
def staticSumState (s : Evm.State) (base off tag width total : Word) : Evm.State :=
  zeroFill (storeAt s (base.add off).val tag) ((base.add off).add (usedHead width)).val (total.sub (usedHead width)).val

/-- The state before a dynamic sum's branch is encoded: the offset at the head, then the tag at
`tail`, then the unused body words zeroed. -/
def dynamicSumState (s : Evm.State) (base off tail tag width inner : Word) : Evm.State :=
  zeroFill (storeAt (storeAt s (base.add off).val (tail.sub base)) tail.val tag)
    (tail.add (usedHead width)).val (inner.sub (usedHead width)).val

private def staticBranch (base label law : Ident) (value : Term) (branch : Ident) (tag : Term) (width : Term) (total : Term) :
    CommandElabM Unit := do
  elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p)
      (v tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
      (short : h.evm.call.calldata.length < wordModulus)
      (fits : (base.add off).val + 32 ≤ wordModulus)
      (clear : ((base.add off).add (usedHead $width)).val + (($total).sub (usedHead $width)).val ≤ wordModulus)
      (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field branch `body) p)
          $(field branch `evidence) [v, .word base, .word (off.add (Word.ofNatModulo 32)), tail])
        ⟨cells, staticSumState h.evm base off $tag $width $total⟩ (.ok r) σ) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [$value v, .word base, .word off, tail]) h (.ok r) σ := by
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    have tagStep (cells : List Cell) := mstore_law stdExt (base.add off) $tag ⟨cells, h.evm⟩ fits
    have zero (cells : List Cell) := zeroizeMemory_law stdExt ((base.add off).add (usedHead $width)) (($total).sub (usedHead $width))
      ⟨cells, storeAt h.evm (base.add off).val $tag⟩ short clear
    simp only [staticSumState] at encode
    -- A zero-width branch (`()`): the run reduces `32 + 0`, so the zeroing law must too.
    try simp [usedHead] at zero encode
    solcore_run $label:ident [inlValue, inrValue]))

private def dynamicBranch (base label law : Ident) (value : Term) (branch : Ident) (tag : Term) (width : Term) (inner : Term) :
    CommandElabM Unit := do
  elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p)
      (v r : Value) (base off tail : Word) (h : Heap) (σ : Evm.State)
      (short : h.evm.call.calldata.length < wordModulus)
      (fits : (base.add off).val + 32 ≤ wordModulus)
      (tagFits : tail.val + 32 ≤ wordModulus)
      (clear : (tail.add (usedHead $width)).val + (($inner).sub (usedHead $width)).val ≤ wordModulus)
      (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field branch `body) p)
          $(field branch `evidence)
          [v, .word tail, .word (Word.ofNatModulo 32), .word (tail.add $inner)])
        ⟨cells, dynamicSumState h.evm base off tail $tag $width $inner⟩ (.ok r) σ) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [$value v, .word base, .word off, .word tail]) h (.ok r) σ := by
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    have offsetStep (cells : List Cell) := mstore_law stdExt (base.add off) (tail.sub base) ⟨cells, h.evm⟩ fits
    have tagStep (cells : List Cell) := mstore_law stdExt tail $tag
      ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ tagFits
    have zero (cells : List Cell) := zeroizeMemory_law stdExt (tail.add (usedHead $width)) (($inner).sub (usedHead $width))
      ⟨cells, storeAt (storeAt h.evm (base.add off).val (tail.sub base)) tail.val $tag⟩ short clear
    simp only [dynamicSumState] at encode
    try simp [usedHead, innerHead] at zero encode
    solcore_run $label:ident [inlValue, inrValue]))

/-- `sum<f, g>`'s `encodeInto` at static branches: `L.inl` and `L.inr`. -/
syntax "solcore_abi_encode_sum_static " ident ident ident ident " using " ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_sum_static $f:ident $ef:ident $g:ident $eg:ident using $s:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(field f `type), $(field g `type)])
    let children ← `([$(field f `member), $(field ef `member), $(field g `member), $(field eg `member)])
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
      implEvidence Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    staticBranch base label (field label `inl) (← `(inlValue $(field f `type) $(field g `type))) ef
      (← `(Word.zero)) (field f `width) (field s `width)
    staticBranch base label (field label `inr) (← `(inrValue $(field f `type) $(field g `type))) eg
      (← `(Word.ofNatModulo 1)) (field g `width) (field s `width)

/-- `sum<f, g>`'s `encodeInto` when a branch is dynamic: `L.inl` and `L.inr`. -/
syntax "solcore_abi_encode_sum_dynamic " ident ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_sum_dynamic $f:ident $ef:ident $g:ident $eg:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(field f `type), $(field g `type)])
    let children ← `([$(field f `member), $(field ef `member), $(field g `member), $(field eg `member)])
    let inner ← `(innerHead $(field f `width) $(field g `width))
    elabCommand (← `(solcore_data $(field label `member) : TraitEvidence :=
      implEvidence Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    dynamicBranch base label (field label `inl) (← `(inlValue $(field f `type) $(field g `type))) ef
      (← `(Word.zero)) (field f `width) inner
    dynamicBranch base label (field label `inr) (← `(inrValue $(field f `type) $(field g `type))) eg
      (← `(Word.ofNatModulo 1)) (field g `width) inner

/-- `encodeVariant<f>` at a branch type: `L.static` writes `[tag][fields]` at the head, `L.dynamic`
an offset at the head and `[tag][fields]` at `tail`. -/
syntax "solcore_abi_encode_variant " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_variant $f:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.encodeVariant.definition as $label in $base
      at [$(field f `type)] with evidenceDictionary [$(field f `member), $(field e `member)]))
    let width := field f `width
    elabCommand (← `(theorem $(field label `static) {p : Program} (ext : Program.Extends $base p)
        (tag inner : Word) (v tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (short : h.evm.call.calldata.length < wordModulus)
        (fits : (base.add off).val + 32 ≤ wordModulus)
        (clear : ((base.add off).add (usedHead $width)).val + (inner.sub (usedHead $width)).val ≤ wordModulus)
        (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field e `body) p) $(field e `evidence)
            [v, .word base, .word (off.add (Word.ofNatModulo 32)), tail])
          ⟨cells, staticSumState h.evm base off tag $width inner⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [.word tag, v, .bool true, .word inner, .word base, .word off, tail]) h (.ok r) σ := by
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have tagStep (cells : List Cell) := mstore_law stdExt (base.add off) tag ⟨cells, h.evm⟩ fits
      have zero (cells : List Cell) := zeroizeMemory_law stdExt ((base.add off).add (usedHead $width)) (inner.sub (usedHead $width))
        ⟨cells, storeAt h.evm (base.add off).val tag⟩ short clear
      simp only [staticSumState] at encode
      solcore_run $label:ident))
    elabCommand (← `(theorem $(field label `dynamic) {p : Program} (ext : Program.Extends $base p)
        (tag inner : Word) (v r : Value) (base off tail : Word) (h : Heap) (σ : Evm.State)
        (short : h.evm.call.calldata.length < wordModulus)
        (fits : (base.add off).val + 32 ≤ wordModulus)
        (tagFits : tail.val + 32 ≤ wordModulus)
        (clear : (tail.add (usedHead $width)).val + (inner.sub (usedHead $width)).val ≤ wordModulus)
        (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field e `body) p) $(field e `evidence)
            [v, .word tail, .word (Word.ofNatModulo 32), .word (tail.add inner)])
          ⟨cells, dynamicSumState h.evm base off tail tag $width inner⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [.word tag, v, .bool false, .word inner, .word base, .word off, .word tail]) h (.ok r) σ := by
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have offsetStep (cells : List Cell) := mstore_law stdExt (base.add off) (tail.sub base) ⟨cells, h.evm⟩ fits
      have tagStep (cells : List Cell) := mstore_law stdExt tail tag
        ⟨cells, storeAt h.evm (base.add off).val (tail.sub base)⟩ tagFits
      have zero (cells : List Cell) := zeroizeMemory_law stdExt (tail.add (usedHead $width)) (inner.sub (usedHead $width))
        ⟨cells, storeAt (storeAt h.evm (base.add off).val (tail.sub base)) tail.val tag⟩ short clear
      simp only [dynamicSumState] at encode
      solcore_run $label:ident))

private def decodeBranch (base label law : Ident) (value : Term) (branch : Ident) (branchTy sumTy : Term)
    (dynamic zero : Bool) : CommandElabM Unit := do
  let size ← `((Evm.calldatasize h.evm).val)
  let start ← if dynamic then `(Evm.calldataload (ptr.add off) h.evm) else `(off)
  let tagCond ← if zero then `(Evm.calldataload (ptr.add $start) h.evm = Word.zero)
    else `(Evm.calldataload (ptr.add $start) h.evm ≠ Word.zero)
  let bounds : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← if dynamic then
      pure #[← `(bracketedBinder| (head : (ptr.add off).val + 32 ≤ $size)),
        ← `(bracketedBinder| (body : ptr.val + ($start).val ≤ $size))]
    else pure #[]
  let dynamicSteps ← if dynamic then
      `(tactic| (have get (cells : List Cell) := reader_read stdExt (ptr.add off) ⟨cells, h.evm⟩ (by dsimp only; omega)
                 have startStep (cells : List Cell) := reader_advance stdExt ptr $start ⟨cells, h.evm⟩ (by dsimp only; omega)))
    else `(tactic| skip)
  elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p)
      (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
      (adv : ptr.val + off.val ≤ $size)
      $bounds*
      (tagHead : (ptr.add $start).val + 32 ≤ $size)
      (tag : $tagCond)
      (decode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field branch `body) p) $(field branch `evidence)
          [decoderValue $branchTy (ptr.add $start), .word (Word.ofNatModulo 32)]) ⟨cells, h.evm⟩ (.ok v) σ) :
      CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
        [decoderValue $sumTy ptr, .word off]) h (.ok ($value v)) σ := by
    have stdExt : Sol.Std.program.Extends p := by solcore_extension
    have step (cells : List Cell) := reader_advance stdExt ptr off ⟨cells, h.evm⟩ (by dsimp only; omega)
    have tagRead (cells : List Cell) := reader_read stdExt (ptr.add $start) ⟨cells, h.evm⟩ (by dsimp only; omega)
    $dynamicSteps:tactic
    simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at decode
    solcore_run $label:ident [decoderValue, inlValue, inrValue, tag]))

/-- A type in constructor form, so that a premise's decoder value spells its type as the body's
calls do. -/
private def reducedType (t : Term) : CommandElabM Term := liftTermElabM do
  let e ← instantiateMVars (← Term.elabTerm t (some (mkConst ``TypeSystem.Ty)))
  let unfold : Name → Bool
    | n@(.str _ last) => last == "type" || [``TypeSystem.Ty.string, ``TypeSystem.Ty.bool, ``TypeSystem.Ty.unit].contains n
    | _ => false
  -- Unfold until nothing changes; a node's `type` names its children's, one level per round, and
  -- no std node nests more than `maxDepth` deep.
  let maxDepth := 16
  let mut e := e
  for _ in [0:maxDepth] do
    let next ← Core.betaReduce (← Meta.deltaExpand e unfold)
    if next == e then break
    e := next
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

private def decodeSum (f df g dg label : Ident) (dynamic : Bool) (base : Ident) : CommandElabM Unit := do
  let types ← `([$(field f `type), $(field g `type), calldataReaderTy])
  let children ← `([readerMember, $(field f `member), $(field g `member), $(field df `member), $(field dg `member)])
  elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIDecode<ABIDecoder(sum($0,$1),$2),sum($0,$1)>».decode.definition
    as $label in $base at $types with evidenceDictionary $children))
  let sumTy ← `(sumType $(field f `type) $(field g `type))
  decodeBranch base label (field label `inl) (← `(inlValue $(field f `type) $(field g `type))) df (← reducedType (field f `type)) sumTy dynamic true
  decodeBranch base label (field label `inr) (← `(inrValue $(field f `type) $(field g `type))) dg (← reducedType (field g `type)) sumTy dynamic false

/-- `sum<f, g>`'s `decode` at the calldata reader for a static sum, whose tag word is at the head:
`L.inl` when the tag is zero, `L.inr` otherwise. -/
syntax "solcore_abi_decode_sum_static " ident ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_decode_sum_static $f:ident $df:ident $g:ident $dg:ident as $label:ident $[in $base]?) =>
    decodeSum f df g dg label false (baseOf base)

/-- The same for a dynamic sum, whose tag word is where its head word points: `head` bounds that
word and `body` the start it names. -/
syntax "solcore_abi_decode_sum_dynamic " ident ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_decode_sum_dynamic $f:ident $df:ident $g:ident $dg:ident as $label:ident $[in $base]?) =>
    decodeSum f df g dg label true (baseOf base)

/-! At `TupleValue<uint256>`, whose representation is `uint256`. -/

solcore_data GenericTupleValue.type : TypeSystem.Ty := .nominal Sol.Std.dispatch.TupleValue.id [uintTy]
solcore_data GenericTupleValue.member : TraitEvidence :=
  implEvidence Sol.Std.dispatch.TupleValue.«impl#Generic».signature [uintTy] []

solcore_abi_attribs_generic GenericTupleValue UintAttribs as TupleValueRepAttribs
solcore_abi_encode_generic GenericTupleValue UintAttribs UintInto as TupleValueRepInto
solcore_abi_decode_generic GenericTupleValue UintDecode as TupleValueRepDecode
solcore_abi_tuple_value_encode UintAttribs UintInto as TupleValueUintInto
solcore_abi_tuple_value_decode UintAttribs UintDecode as TupleValueUintDecode

/-! Static sums at std's types, `sum<uint256, bool>` and `sum<uint256, address>`, and `encodeVariant`
at `uint256`. A dynamic sum's branch is dynamic, and its law's premise names that branch's codec:
`StdProofsTest/ABIGeneric.lean` runs the dynamic commands at `sum<uint256, memory<string>>`. -/

solcore_abi_attribs_sum UintAttribs AddressAttribs as UintAddressSum

solcore_abi_encode_sum_static UintAttribs UintInto BoolAttribs BoolInto using UintBoolSum as UintBoolSumInto
solcore_abi_decode_sum_static UintAttribs UintDecode AddressAttribs AddressDecode as UintAddressSumDecode
solcore_abi_encode_variant UintAttribs UintInto as UintVariant

end Solcore.Prove.StdLaws
