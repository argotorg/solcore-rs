import StdProofs.ABI.Attribs
import StdProofs.ABI.Encode
import StdProofs.ABI.Pairs
import StdProofs.Memory
import StdProofs.Reps
import StdProofs.DispatchSignatures

/-! ABIGeneric's bodies and dispatch's `TupleValue` ABI impls.

`abiSumReader` at the calldata reader. The default `ABIAttribs` through `Generic` is a node of
`Attribs` (`solcore_abi_attribs_generic`). The default `ABIEncode.encodeInto`, `encode` and
`decode` through `Generic`, and `TupleValue`'s `encodeInto` and `decode` through `ABITuple`, are
commands whose laws take the laws of the bodies they call as premises: `Generic.from` or
`Generic.to`, and the representation's or `ABITuple`'s encoder or decoder. Each command takes an
optional `in <program>`: a project whose own instance is among its nodes (its `Generic` impl, a
branch type) names its program, and the laws then extend that program. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (discharge evidenceDictionary)

private def part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)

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
    let types ← `([$(part g `type), $(part r `type)])
    let children ← `([$(part g `member), $(part r `member)])
    elabCommand (← `(solcore_data $(part label `type) : TypeSystem.Ty := $(part g `type)))
    elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
      discharge Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».signature $types $children))
    elabCommand (← `(abbrev $(part label `width) : Word := $(part r `width)))
    elabCommand (← `(abbrev $(part label `static) : Bool := $(part r `static)))
    elabCommand (← `(solcore_derive Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».headSize.definition as $(part label `Head) in $base
      at $types with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.word $(part label `width))) leaving id))
    elabCommand (← `(solcore_derive Sol.Std.ABIGeneric.«impl#ABIAttribs<$0>».isStatic.definition as $(part label `Static) in $base
      at $types with evidenceDictionary $children
      | (proxy : Value) => [proxy] yields (.ok (.bool $(part label `static))) leaving id))

/-! The default `ABIEncode<a>.encodeInto` and `encode` through `Generic<a, rep>`: `rep`'s encoder at
`Generic.from(x)`. `G` is a `Generic` node with its `From` body, `R` `rep`'s attribs node and `E`
`rep`'s encoder (`E.member`, `E.body`, `E.evidence`). -/

syntax "solcore_abi_encode_generic " ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_generic $g:ident $r:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(part g `type), $(part r `type)])
    let children ← `([$(part g `member), $(part r `member), $(part e `member)])
    elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
      discharge Sol.Std.ABIGeneric.«impl#ABIEncode<$0>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<$0>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.encode.definition as $(part label `Encode) in $base
      at $types with evidenceDictionary $children))
    for (body, law) in [(label, part label `law), (part label `Encode, part label `Encode.law)] do
      elabCommand (← `(theorem $law {p : Program} (ext : Program.Extends $base p)
          (x rep tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
          (fromRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part g `From.body) p) $(part g `From.evidence) [x])
            ⟨cells, h.evm⟩ (.ok rep) h.evm)
          (encodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part e `body) p) $(part e `evidence)
            [rep, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
          CallOutcome (invokeBody p ($(part body `body) p) $(part body `evidence) [x, .word base, .word off, tail]) h
            (.ok r) σ := by
        solcore_run $body:ident))
    -- `encode` as a caller's run meets it: the function applied at its instantiation.
    elabCommand (← `(theorem $(part label `Encode.call) {p : Program} (ext : Program.Extends $base p)
        (x rep tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (fromRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part g `From.body) p) $(part g `From.evidence) [x])
          ⟨cells, h.evm⟩ (.ok rep) h.evm)
        (encodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part e `body) p) $(part e `evidence)
          [rep, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
        CallOutcome (applyFunction p $(part label `Encode.instantiation) $(part label `Encode.evidence)
          [x, .word base, .word off, tail]) h (.ok r) σ := by
      rw [applyFunction_of_instance ($(part label `Encode.instance_eq) p ext)]
      exact $(part label `Encode.law) ext x rep tail r base off h σ fromRep encodeRep))

/-! `decode` through `Generic<a, rep>` at the calldata reader: `Generic.to` of `rep`'s decoding. `D`
is `rep`'s decoder node (`D.type`, `D.member`, `D.body`, `D.evidence`). -/

syntax "solcore_abi_decode_generic " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_decode_generic $g:ident $d:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(part g `type), $(part d `type), calldataReaderTy])
    let children ← `([$(part g `member), readerMember, $(part d `member)])
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.decode.definition as $label in $base
      at $types with evidenceDictionary $children))
    elabCommand (← `(theorem $(part label `law) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (rep x : Value) (h : Heap) (σ : Evm.State)
        (decodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part d `body) p) $(part d `evidence)
          [decoderValue $(part d `type) ptr, .word off]) ⟨cells, h.evm⟩ (.ok rep) σ)
        (toX : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part g `To.body) p) $(part g `To.evidence) [rep])
          ⟨cells, σ⟩ (.ok x) σ) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [decoderValue $(part g `type) ptr, .word off]) h
          (.ok x) σ := by
      simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at decodeRep
      solcore_run $label:ident [decoderValue]))
    -- `decode` as a caller's run meets it: the function applied at its instantiation.
    elabCommand (← `(theorem $(part label `call) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (rep x : Value) (h : Heap) (σ : Evm.State)
        (decodeRep : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part d `body) p) $(part d `evidence)
          [decoderValue $(part d `type) ptr, .word off]) ⟨cells, h.evm⟩ (.ok rep) σ)
        (toX : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part g `To.body) p) $(part g `To.evidence) [rep])
          ⟨cells, σ⟩ (.ok x) σ) :
        CallOutcome (applyFunction p $(part label `instantiation) $(part label `evidence)
          [decoderValue $(part g `type) ptr, .word off]) h (.ok x) σ := by
      rw [applyFunction_of_instance ($(part label `instance_eq) p ext)]
      exact $(part label `law) ext ptr off rep x h σ decodeRep toX))

/-! dispatch's `TupleValue<t>`: `encodeInto` is `ABITuple<t>`'s, and `decode` wraps `ABITuple<t>`'s
decoding. `A` is `t`'s attribs node, `E` its encoder and `D` its decoder; `L.Tuple` is the
`ABITuple<t>` body whose law the command's law takes as a premise. -/

syntax "solcore_abi_tuple_value_encode " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple_value_encode $a:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let ty := part a `type
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIEncode<ABITuple($0)>».encodeInto.definition as $(part label `Tuple) in $base
      at [$ty] with evidenceDictionary [$(part e `member), $(part a `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIEncode<TupleValue($0)>».encodeInto.definition as $label in $base
      at [$ty] with evidenceDictionary [$(part a `member), $(part e `member)]))
    elabCommand (← `(theorem $(part label `law) {p : Program} (ext : Program.Extends $base p)
        (v tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (tuple : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part label `Tuple.body) p) $(part label `Tuple.evidence)
          [abiTuple $ty v, .word base, .word off, tail]) ⟨cells, h.evm⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence) [tupleValue $ty v, .word base, .word off, tail]) h
          (.ok r) σ := by
      simp only [abiTuple, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at tuple
      solcore_run $label:ident [tupleValue]))

syntax "solcore_abi_tuple_value_decode " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_tuple_value_decode $a:ident $d:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let ty := part a `type
    elabCommand (← `(solcore_prepare Sol.Std.std.«impl#ABIDecode<ABIDecoder(ABITuple($1),$0),$2>».decode.definition as $(part label `Tuple) in $base
      at [calldataReaderTy, $ty, $ty] with evidenceDictionary [readerMember, $(part d `member), $(part a `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.dispatch.«impl#ABIDecode<ABIDecoder(TupleValue($0),$1),TupleValue($0)>».decode.definition
      as $label in $base at [$ty, calldataReaderTy] with evidenceDictionary [readerMember, $(part a `member), $(part d `member)]))
    elabCommand (← `(solcore_prepare Sol.Std.std.getReader.definition as $(part label `Reader) in $base
      at [TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$ty], calldataReaderTy]))
    elabCommand (← `(theorem $(part label `law) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
        (tuple : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part label `Tuple.body) p) $(part label `Tuple.evidence)
          [decoderValue (TypeSystem.Ty.nominal Sol.Std.std.ABITuple.id [$ty]) ptr, .word off]) ⟨cells, h.evm⟩ (.ok v) σ) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
            [decoderValue (TypeSystem.Ty.nominal Sol.Std.dispatch.TupleValue.id [$ty]) ptr, .word off]) h
          (.ok (tupleValue $ty v)) σ := by
      simp only [decoderValue, TypeSystem.Ty.nominal, TypeSystem.Ty.applyMany, List.foldl_cons, List.foldl_nil] at tuple
      solcore_run $label:ident [$(part label `Reader):ident, decoderValue, tupleValue]))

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

/-- The state before a dynamic sum's branch is encoded: the offset at the head, the tag at `tail`,
then the unused body words zeroed. -/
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
      (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part branch `body) p)
          $(part branch `evidence) [v, .word base, .word (off.add (Word.ofNatModulo 32)), tail])
        ⟨cells, staticSumState h.evm base off $tag $width $total⟩ (.ok r) σ) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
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
      (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part branch `body) p)
          $(part branch `evidence)
          [v, .word tail, .word (Word.ofNatModulo 32), .word (tail.add $inner)])
        ⟨cells, dynamicSumState h.evm base off tail $tag $width $inner⟩ (.ok r) σ) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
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
    let types ← `([$(part f `type), $(part g `type)])
    let children ← `([$(part f `member), $(part ef `member), $(part g `member), $(part eg `member)])
    elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
      discharge Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    staticBranch base label (part label `inl) (← `(inlValue $(part f `type) $(part g `type))) ef
      (← `(Word.zero)) (part f `width) (part s `width)
    staticBranch base label (part label `inr) (← `(inrValue $(part f `type) $(part g `type))) eg
      (← `(Word.ofNatModulo 1)) (part g `width) (part s `width)

/-- `sum<f, g>`'s `encodeInto` when a branch is dynamic: `L.inl` and `L.inr`. -/
syntax "solcore_abi_encode_sum_dynamic " ident ident ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_sum_dynamic $f:ident $ef:ident $g:ident $eg:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    let types ← `([$(part f `type), $(part g `type)])
    let children ← `([$(part f `member), $(part ef `member), $(part g `member), $(part eg `member)])
    let inner ← `(innerHead $(part f `width) $(part g `width))
    elabCommand (← `(solcore_data $(part label `member) : TraitEvidence :=
      discharge Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».signature $types $children))
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIEncode<sum($0,$1)>».encodeInto.definition as $label in $base
      at $types with evidenceDictionary $children))
    dynamicBranch base label (part label `inl) (← `(inlValue $(part f `type) $(part g `type))) ef
      (← `(Word.zero)) (part f `width) inner
    dynamicBranch base label (part label `inr) (← `(inrValue $(part f `type) $(part g `type))) eg
      (← `(Word.ofNatModulo 1)) (part g `width) inner

/-- `encodeVariant<f>` at a branch type: `L.static` writes `[tag][fields]` at the head, `L.dynamic`
an offset at the head and `[tag][fields]` at `tail`. -/
syntax "solcore_abi_encode_variant " ident ident " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_abi_encode_variant $f:ident $e:ident as $label:ident $[in $base]?) => do
    let base := baseOf base
    elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.encodeVariant.definition as $label in $base
      at [$(part f `type)] with evidenceDictionary [$(part f `member), $(part e `member)]))
    let width := part f `width
    elabCommand (← `(theorem $(part label `static) {p : Program} (ext : Program.Extends $base p)
        (tag inner : Word) (v tail r : Value) (base off : Word) (h : Heap) (σ : Evm.State)
        (short : h.evm.call.calldata.length < wordModulus)
        (fits : (base.add off).val + 32 ≤ wordModulus)
        (clear : ((base.add off).add (usedHead $width)).val + (inner.sub (usedHead $width)).val ≤ wordModulus)
        (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part e `body) p) $(part e `evidence)
            [v, .word base, .word (off.add (Word.ofNatModulo 32)), tail])
          ⟨cells, staticSumState h.evm base off tag $width inner⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
          [.word tag, v, .bool true, .word inner, .word base, .word off, tail]) h (.ok r) σ := by
      have stdExt : Sol.Std.program.Extends p := by solcore_extension
      have tagStep (cells : List Cell) := mstore_law stdExt (base.add off) tag ⟨cells, h.evm⟩ fits
      have zero (cells : List Cell) := zeroizeMemory_law stdExt ((base.add off).add (usedHead $width)) (inner.sub (usedHead $width))
        ⟨cells, storeAt h.evm (base.add off).val tag⟩ short clear
      simp only [staticSumState] at encode
      solcore_run $label:ident))
    elabCommand (← `(theorem $(part label `dynamic) {p : Program} (ext : Program.Extends $base p)
        (tag inner : Word) (v r : Value) (base off tail : Word) (h : Heap) (σ : Evm.State)
        (short : h.evm.call.calldata.length < wordModulus)
        (fits : (base.add off).val + 32 ≤ wordModulus)
        (tagFits : tail.val + 32 ≤ wordModulus)
        (clear : (tail.add (usedHead $width)).val + (inner.sub (usedHead $width)).val ≤ wordModulus)
        (encode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part e `body) p) $(part e `evidence)
            [v, .word tail, .word (Word.ofNatModulo 32), .word (tail.add inner)])
          ⟨cells, dynamicSumState h.evm base off tail tag $width inner⟩ (.ok r) σ) :
        CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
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
      (decode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(part branch `body) p) $(part branch `evidence)
          [decoderValue $branchTy (ptr.add $start), .word (Word.ofNatModulo 32)]) ⟨cells, h.evm⟩ (.ok v) σ) :
      CallOutcome (invokeBody p ($(part label `body) p) $(part label `evidence)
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
  let mut e := e
  for _ in [0:8] do e ← Core.betaReduce (← Meta.deltaExpand e unfold)
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

private def decodeSum (f df g dg label : Ident) (dynamic : Bool) (base : Ident) : CommandElabM Unit := do
  let types ← `([$(part f `type), $(part g `type), calldataReaderTy])
  let children ← `([readerMember, $(part f `member), $(part g `member), $(part df `member), $(part dg `member)])
  elabCommand (← `(solcore_prepare Sol.Std.ABIGeneric.«impl#ABIDecode<ABIDecoder(sum($0,$1),$2),sum($0,$1)>».decode.definition
    as $label in $base at $types with evidenceDictionary $children))
  let sumTy ← `(sumType $(part f `type) $(part g `type))
  decodeBranch base label (part label `inl) (← `(inlValue $(part f `type) $(part g `type))) df (← reducedType (part f `type)) sumTy dynamic true
  decodeBranch base label (part label `inr) (← `(inrValue $(part f `type) $(part g `type))) dg (← reducedType (part g `type)) sumTy dynamic false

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
  discharge Sol.Std.dispatch.TupleValue.«impl#Generic».signature [uintTy] []

solcore_abi_attribs_generic GenericTupleValue UintAttribs as TupleValueRepAttribs
solcore_abi_encode_generic GenericTupleValue UintAttribs UintInto as TupleValueRepInto
solcore_abi_decode_generic GenericTupleValue UintDecode as TupleValueRepDecode
solcore_abi_tuple_value_encode UintAttribs UintInto as TupleValueUintInto
solcore_abi_tuple_value_decode UintAttribs UintDecode as TupleValueUintDecode

/-! Static sums at std's types, `sum<uint256, bool>` and `sum<uint256, address>`, and `encodeVariant`
at `uint256`. A dynamic sum's branch is dynamic, and its law's premise names that branch's codec:
`StdProofsTest/TABIGeneric.lean` runs the dynamic commands at `sum<uint256, memory<string>>`. -/

solcore_abi_attribs_sum UintAttribs AddressAttribs as UintAddressSum

solcore_abi_encode_sum_static UintAttribs UintInto BoolAttribs BoolInto using UintBoolSum as UintBoolSumInto
solcore_abi_decode_sum_static UintAttribs UintDecode AddressAttribs AddressDecode as UintAddressSumDecode
solcore_abi_encode_variant UintAttribs UintInto as UintVariant

end Solcore.Prove.StdLaws
