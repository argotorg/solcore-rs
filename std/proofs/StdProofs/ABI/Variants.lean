import StdProofs.ABIGeneric
import StdProofs.CalldataArrays
import StdProofs.WordHelpers
import Solcore.Prove.Project.Entry.Prepare

/-! The SAIL writer's generated `AbiDecode.decode` for a project enum whose variants each carry
one ABI value and whose payloads make it dynamic.

The generated body reads the enum through `abiSumReader` (here its dynamic case), reads a tag
word, and compares it with `keccakLit("<Variant>(<sig>)")` for each variant in order. A match
decodes the payload at offset 32 and returns `Generic.to(inl …)`/`inr …`, which is the variant's
constructor; no match is `absurd()`.

`solcore_abi_decode_variant X as L in <program> | C₁ "C₁(s₁)" : t₁ by D₁ | … using [facts]`
prepares `X.impl#AbiDecode.decode` at the calldata reader as `L`, with `X`'s `Generic.to`, and
states:
- `L.Cᵢ.tag`: the tag word, a numeral; `L.Cᵢ.tag_hash` shows it is the keccak of the string.
- `L.Cᵢ.law`: when the tag word is `L.Cᵢ.tag` and the payload decoder `Dᵢ` returns `v` at the tag
  word's end, the decode returns `Cᵢ` holding `v`.
- `L.other`: a tag word that is none of the tags reverts with no data.
- `L.Static.law` and `L.Head.law`: `X`'s `isStatic` is false and its `headSize` is 32.

The string after each variant's name, between the parentheses, is the payload's signature leaf:
the law spells it as bytes. `facts` are what the run needs to evaluate the generated
`isStatic` test and the leaves' `sigStr` (the payloads' `Attribs.static` and the leaves'
`.bytes`). A payload with a composite signature is not covered. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval UnitABI
open Core (Word wordModulus)
open Tactic (implEvidence evidenceDictionary)

open Solcore.Prove.Project.Entry (field)

/-- A string's UTF-8 bytes, as a list literal. -/
private def bytesLit (s : String) : CommandElabM Term := do
  let bytes : Array Term := s.toUTF8.data.map fun b => Syntax.mkNumLit (toString b.toNat)
  `([$bytes,*])

/-- `solcore_run`'s fact list, from terms. -/
private def runFacts (ts : Array Term) : CommandElabM (Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma ",") := do
  let ls ← ts.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  return ls

/-- The payload's signature leaf: the text between the variant string's first `(` and last `)`. -/
private def leafOf (s : String) : String :=
  match s.splitOn "(" with
  | _ :: rest => ("(".intercalate rest).dropEndWhile (· == ')') |>.toString
  | [] => s

syntax "solcore_abi_decode_variant " ident " as " ident " in " ident
  (" | " ident str " : " term:max " by " ident)+ (" using " "[" term,* "]")? : command

elab_rules : command
  | `(solcore_abi_decode_variant $x:ident as $label:ident in $base:ident
      $[| $cs:ident $ss:str : $ts by $ds:ident]* $[using [$facts,*]]?) => do
    let facts : Array Term := (facts.map (·.getElems)).getD #[]
    let arms := (cs.zip (ss.map (·.getString))).zip (ts.zip ds) |>.map fun ((c, s), (t, d)) => (c, s, t, d)
    let adt := field x `id
    let adtTy ← `(TypeSystem.Ty.nominal $adt [])
    elabCommand (← `(solcore_prepare $(field x `«impl#AbiDecode».decode.definition) as $label
      at [calldataReaderTy] with evidenceDictionary [readerMember]))
    elabCommand (← `(solcore_prepare $(field x `«impl#Generic».to.definition) as $(field label `To)))
    -- Each tag word, computed here, as a numeral and its hash.
    for (c, s, _, _) in arms do
      let n := (Evm.hashBytes s.toUTF8.data.toList).val
      elabCommand (← `(abbrev $(field label (c.getId ++ `tag)) : Word := Word.ofNatModulo $(Syntax.mkNumLit (toString n))))
      elabCommand (← `(theorem $(field label (c.getId ++ `tag_hash)) :
          $(field label (c.getId ++ `tag)) = Evm.hashBytes $(← bytesLit s) := by
        rw [$(mkCIdent ``Tactic.Keccak.hashBytes_eq):term]
        decide +kernel))
    let tags : Array Term := arms.map fun (c, _, _, _) => (field label (c.getId ++ `tag) : Term)
    -- The leaves' bytes, which the run needs to spell each compared string.
    let leafNames : Array Ident := (Array.range arms.size).map fun i => mkIdent (.mkSimple s!"leaf{i}")
    let leafFacts ← (arms.zip leafNames).mapM fun ((_, s, _, _), n) => do
      `(tactic| have $n:ident : $(Syntax.mkStrLit (leafOf s)).toByteArray.data.toList = $(← bytesLit (leafOf s)) :=
        by decide +kernel)
    let size ← `((Evm.calldatasize h.evm).val)
    let start ← `(Evm.calldataload (ptr.add off) h.evm)
    let tagAt ← `(ptr.add $start)
    let sumStep ← `(tactic| have sum (cells : List Cell) : CallOutcome (applyFunction p SumReader.instantiation
        SumReader.evidence [calldataReader ptr, .word off, .bool false]) ⟨cells, h.evm⟩
        (.ok (calldataReader $tagAt)) h.evm := by
      rw [applyFunction_of_instance (SumReader.instance_eq p std)]
      exact SumReader.dynamic std ptr off ⟨cells, h.evm⟩ bound head body)
    let readStep ← `(tactic| have read (cells : List Cell) := reader_read std $tagAt ⟨cells, h.evm⟩ (by dsimp only; omega))
    for i in [0:arms.size] do
      let (c, _, t, d) := arms[i]!
      let index := Syntax.mkNumLit (toString i)
      let earlier := tags.extract 0 i
      let differNames : Array Ident := (Array.range i).map fun j => mkIdent (.mkSimple s!"differ{j}")
      let differ ← (earlier.zip differNames).mapM fun (e, n) =>
        `(tactic| have $n:ident : $(tags[i]!) ≠ $e := by decide)
      elabCommand (← `(theorem $(field label (c.getId ++ `law)) {p : Program} (ext : Program.Extends $base p)
          (ptr off : Word) (v : Value) (h : Heap) (σ : Evm.State)
          (bound : ptr.val + off.val ≤ $size)
          (head : (ptr.add off).val + 32 ≤ $size)
          (body : ptr.val + ($start).val ≤ $size)
          (inner : ($tagAt).val + 32 ≤ $size)
          (tag : Evm.calldataload $tagAt h.evm = $(tags[i]!))
          (decode : ∀ cells : List Cell, CallOutcome (invokeBody p ($(field d `body) p) $(field d `evidence)
            [decoderValue $t $tagAt, .word (Word.ofNatModulo 32)]) ⟨cells, h.evm⟩ (.ok v) σ) :
          CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
            [decoderValue $adtTy ptr, .word off]) h
            (.ok (.constructed ⟨⟨$adt, $index⟩, [], [$t], $adtTy⟩ [v])) σ := by
        have std : Sol.Std.program.Extends p := by solcore_extension
        $sumStep:tactic
        $readStep:tactic
        $(leafFacts ++ differ)*
        solcore_run $label:ident [$(← runFacts (#[← `(reader_constructed), ← `(decoder_constructed), ← `(tag),
          (field label `To : Term)] ++ tags ++ leafNames.map (·) ++ differNames.map (·) ++ facts ++
          #[← `(List.cons_append), ← `(List.nil_append)])),*]))
    let missNames : Array Ident := (Array.range tags.size).map fun j => mkIdent (.mkSimple s!"miss{j}")
    let missBinders ← (tags.zip missNames).mapM fun (e, n) =>
      `(bracketedBinder| ($n : Evm.calldataload $tagAt h.evm ≠ $e))
    elabCommand (← `(solcore_absurd at $adtTy as $(field label `Absurd) in $base))
    elabCommand (← `(theorem $(field label `other) {p : Program} (ext : Program.Extends $base p)
        (ptr off : Word) (h : Heap)
        (bound : ptr.val + off.val ≤ $size)
        (head : (ptr.add off).val + 32 ≤ $size)
        (body : ptr.val + ($start).val ≤ $size)
        (inner : ($tagAt).val + 32 ≤ $size)
        $missBinders* :
        CallOutcome (invokeBody p ($(field label `body) p) $(field label `evidence)
          [decoderValue $adtTy ptr, .word off]) h (.error (.fault (.halted (.revert [])))) h.evm := by
      have std : Sol.Std.program.Extends p := by solcore_extension
      $sumStep:tactic
      $readStep:tactic
      $leafFacts*
      solcore_run $label:ident [$(← runFacts (#[← `(reader_constructed), ← `(decoder_constructed)] ++
        missNames.map (·) ++ leafNames.map (·) ++ facts ++ #[← `(List.cons_append), ← `(List.nil_append)])),*]))
    -- `isStatic` and `headSize`: a dynamic enum takes one offset word.
    elabCommand (← `(solcore_prepare $(field x `«impl#AbiAttribs».isStatic.definition) as $(field label `Static)))
    elabCommand (← `(solcore_prepare $(field x `«impl#AbiAttribs».headSize.definition) as $(field label `Head)))
    elabCommand (← `(theorem $(field label `Static.law) {p : Program} (ext : Program.Extends $base p)
        (proxy : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(field label `Static.body) p) $(field label `Static.evidence) [proxy]) h
          (.ok (.bool false)) h.evm := by
      solcore_run $(field label `Static):ident [$(← runFacts facts),*]))
    elabCommand (← `(theorem $(field label `Head.law) {p : Program} (ext : Program.Extends $base p)
        (proxy : Value) (h : Heap) :
        CallOutcome (invokeBody p ($(field label `Head.body) p) $(field label `Head.evidence) [proxy]) h
          (.ok (.word (Word.ofNatModulo 32))) h.evm := by
      have static (cells : List Cell) (v : Value) := $(field label `Static.law) ext v ⟨cells, h.evm⟩
      solcore_run $(field label `Head):ident [$(← runFacts facts),*]))

end Solcore.Prove.StdLaws
