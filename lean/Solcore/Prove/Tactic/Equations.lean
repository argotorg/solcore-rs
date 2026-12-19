import Solcore.Prove.Tactic.Cells

/-! The evaluator's equations in `solcore_eval`, the set `solcore_run` simplifies with: how each
expression form, statement form, primitive operator and `EvalM` action steps. The lemmas stated
here are the ones a run needs in another form than the evaluator's own: a literal hash
(`concreteKeccak`), a symbolic string allocation (`stringAlloc_of_step`), an empty coercion or
binder list, and an operator at its operand type before dispatch. -/

namespace Solcore.Prove
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

-- Expression forms.
attribute [solcore_eval] evalForm_literal evalForm_integerLiteral evalForm_fromIntegerLiteral
  evalForm_fromInteger
  evalForm_stringPrim evalForm_reference evalForm_group evalForm_tuple evalForm_unary evalForm_binary
  evalForm_conditional evalForm_constructor evalForm_member evalForm_proxy evalForm_builtinCall
  evalForm_lambda copyEnvironment

-- A literal's constant as the value it stands for.
attribute [solcore_eval] ConstantValue.toValue ConstantValues.toValues

-- String primitives.
attribute [solcore_eval] applyStringPrim_literal applyStringPrim_concat applyStringPrim_length
  applyStringPrim_keccak applyStringPrim_keccakWord applyStringPrim_allocWord applyStringPrim_revert

-- Lists of expressions and statements, and statement forms.
attribute [solcore_eval] evalExpressions_nil evalExpressions_cons evalStatements_nil
  evalStatements_cons evalFunctionStatements_nil evalFunctionStatements_cons evalForItems_nil
  evalForItems_cons evalForItem_expression evalForItem_assign evalStatementForm_returnUnit
  evalStatementForm_returnValue evalStatementForm_expression evalStatementForm_assign
  evalStatementForm_ifThen evalStatementForm_block evalStatementForm_forLoop
  evalStatementForm_whileLoop evalStatementForm_break evalStatementForm_continue

-- References, locals, binders and control.
attribute [solcore_eval] evalReference evalLocal evalIntegerLiteral evalCoercions packValues
  lookupLocal? allocateBinders allocate allocateCell resolveLocal writeLocal rootInitial? leave
  restoreControl shortCircuit? evaluatesRight applyBinary operandType?

-- Cells past a callee's suffix, at a heap's own cells (`Cells` has the caller-side forms).
attribute [solcore_eval] readCell?_fresh readCell?_fresh_zero writeValue?_fresh

-- The `EvalM` monad.
attribute [solcore_eval] require_some require_none test_true test_false EvalM.outcome_bind
  EvalM.outcome_map EvalM.outcome_pure EvalM.outcome_fault EvalM.outcome_get EvalM.outcome_set
  EvalM.outcome_refuse

open Lean Meta in
/-- Normalize literal byte lists and encoded constant words. The kernel checks the computed digest. -/
simproc [solcore_eval, solcore_law] concreteKeccak (Evm.hashBytes _) := fun e => do
  let input := e.appArg!
  if input.hasFVar || input.hasMVar || input.hasLooseBVars then return .continue
  let bytes? ← withTransparency .all do
    if input.isAppOf ``Evm.wordBytes then do
      let some n ← getNatValue? (← whnf (← mkAppM ``Fin.val #[input.appArg!])) | pure none
      pure (some (Evm.wordBytes (Core.Word.ofNatModulo n)))
    else do
      let bytes ← getListLitOf? input fun byte => do
        if let some b ← getUInt8Value? byte then return some b
        let n ← whnf (mkApp (mkConst ``UInt8.toNat) byte)
        return (← getNatValue? n).map UInt8.ofNat
      pure (bytes.map Array.toList)
  let some bytes := bytes? | return .continue
  let result := mkApp (mkConst ``Core.Word.ofNatModulo) (mkNatLit (Evm.hashBytes bytes).val)
  let eq ← mkEq e result
  let proof ← mkAuxLemma [] eq (← mkDecideProof eq)
  return .done { expr := result, proof? := some (mkConst proof) }

open Lean Meta in
/-- The number of a word numeral: `Word.ofNatModulo n` at a literal `n`, or `Word.zero`. -/
private def wordNumeral? (e : Expr) : MetaM (Option Nat) := do
  if e.isConstOf ``Core.Word.zero then return some 0
  let_expr Core.Word.ofNatModulo n := e | return none
  return (← getNatValue? n).map (· % Core.wordModulus)

open Lean Meta in
/-- Decide whether two word numerals are equal, as a match against a literal pattern needs. The
kernel checks the decision. -/
simproc [solcore_eval, solcore_law] wordNumeralEq ((_ : Core.Word) = _) := fun e => do
  let_expr Eq _ lhs rhs := e | return .continue
  let some a ← wordNumeral? lhs | return .continue
  let some b ← wordNumeral? rhs | return .continue
  if a == b then
    let proof ← mkDecideProof e
    return .done { expr := mkConst ``True, proof? := some (mkApp2 (mkConst ``eq_true) e proof) }
  let proof ← mkDecideProof (mkNot e)
  return .done { expr := mkConst ``False, proof? := some (mkApp2 (mkConst ``eq_false) e proof) }

/-- Supply a symbolic allocation step before simplifying the surrounding continuation. -/
theorem stringAlloc_of_step {bs : Evm.Bytes} {ptr : Core.Word} {s t : Evm.State}
    (step : Evm.StringMemory.allocWord bs s = .next (some ptr) t) (cells : List Cell) :
    (applyStringPrim .allocWord [.string bs]).outcome ⟨cells, s⟩ = some (.ok (.word ptr), ⟨cells, t⟩) := by
  have observe {op vs h v k} (run : Dynamic.StringPrim.Applies op vs h v k) :
      (applyStringPrim op vs).outcome h = some (.ok v, k) := by
    rw [applyStringPrim_outcome, run]
  exact observe (Dynamic.StringPrim.allocWord_applies (h := ⟨cells, s⟩) step)

-- Run the first action before simplifying the continuation at an unknown heap.
attribute [solcore_eval ↓] EvalM.outcome_bind EvalM.outcome_map

@[solcore_eval] theorem owned_nilCoercions (ids : List RequirementId) :
    ownedRequirements? ids [] = some ids := by simp [ownedRequirements?, coercionRequirementIds]

@[solcore_eval] theorem extend_noBinders (owner : Resolved.DeclarationId)
    (ctx : SourceSemantics.Context) : extendBinders? owner ctx [] = some ctx := rfl

@[solcore_eval] theorem word_literal_zero : Core.Word.ofNatModulo 0 = Core.Word.zero := rfl

/-- Wait for the evaluated argument list before opening builtin dispatch. -/
@[solcore_eval] theorem outcome_applyBuiltin (fn : BuiltinFunctionId) (args : List Value) (h : Heap) :
    (applyBuiltin fn args).outcome h =
      (match builtinValue? fn args with
       | some v => pure v
       | none => match builtinFault? fn args with
         | some reason => fault reason
         | none => refuse (.notCovered "builtin function on these values") : EvalM Value).outcome h :=
  rfl

/-- Dispatch the primitive operator once at its operand type. -/
@[solcore_eval] theorem binary_word (op : Syntax.BinaryOp) (a b : Core.Word) :
    binaryValue? (some (.constructor (.builtin .word))) op (.word a) (.word b) =
      binaryPrimitiveValue? op (.word a) (.word b) := rfl

@[solcore_eval] theorem binary_integer (op : Syntax.BinaryOp) (a b : Int) :
    binaryValue? (some (.constructor (.builtin .integer))) op (.integer a) (.integer b) =
      binaryPrimitiveValue? op (.integer a) (.integer b) := rfl

@[solcore_eval] theorem binary_bool (op : Syntax.BinaryOp) (a b : Bool) :
    binaryValue? (some (.constructor (.builtin .bool))) op (.bool a) (.bool b) =
      binaryPrimitiveValue? op (.bool a) (.bool b) := rfl

@[solcore_eval] theorem binary_unit (op : Syntax.BinaryOp) :
    binaryValue? (some (.constructor (.builtin .unit))) op .unit .unit = binaryPrimitiveValue? op .unit .unit := rfl

@[solcore_eval] theorem binary_fixed (t : TypeSystem.FixedInteger) (op : Syntax.BinaryOp)
    (a b : Core.Word) : binaryValue? (some (.constructor (.builtin (.fixed t)))) op (.word a) (.word b) =
      if fixedBinaryOwn t op then fixedWordValue? t op a b
      else binaryPrimitiveValue? op (.word a) (.word b) := rfl

@[solcore_eval] theorem unary_word (op : Syntax.UnaryOp) (v : Core.Word) :
    unaryValue? (some (.constructor (.builtin .word))) op (.word v) = unaryPrimitiveValue? op (.word v) := rfl

@[solcore_eval] theorem unary_integer (op : Syntax.UnaryOp) (v : Int) :
    unaryValue? (some (.constructor (.builtin .integer))) op (.integer v) = unaryPrimitiveValue? op (.integer v) := rfl

@[solcore_eval] theorem unary_bool (op : Syntax.UnaryOp) (v : Bool) :
    unaryValue? (some (.constructor (.builtin .bool))) op (.bool v) = unaryPrimitiveValue? op (.bool v) := rfl

@[solcore_eval] theorem unary_fixed (t : TypeSystem.FixedInteger) (op : Syntax.UnaryOp)
    (v : Core.Word) : unaryValue? (some (.constructor (.builtin (.fixed t)))) op (.word v) =
      if narrowBitNot t op then some (.word (v.bitNot.bitAnd (fixedLowMask t)))
      else unaryPrimitiveValue? op (.word v) := rfl

-- Primitive operators at word, integer and fixed-width types, and builtin functions.
attribute [solcore_eval] binaryPrimitiveValue? wordBinaryValue? integerBinaryValue?
  unaryPrimitiveValue? binaryPanic? primitivePanic? fixedType? narrowBitNot fixedBinaryOwn
  fixedWordValue? fixedChecked fixedDivision fixedUnchecked fixedUncheckedDivision
  fixedPanic? fixedCheckedPanic? fixedDivisionPanic?
  List.getElem?_cons_zero scalarEqual? builtinValue? builtinFault? wordOpcodeValue opcodeWords WordOpcode.apply
  appliedCallable applyValue

-- Builtin types, unfolded to constructor form.
attribute [solcore_eval] TypeSystem.Ty.word TypeSystem.Ty.bool TypeSystem.Ty.integer TypeSystem.Ty.unit
  TypeSystem.Ty.fixed TypeSystem.Ty.string TypeSystem.Ty.nominal TypeSystem.Ty.applyMany

end Solcore.Prove
