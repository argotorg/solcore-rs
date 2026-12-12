import Solcore.SourceSemantics.Dynamic.Evaluation

/-!
# Primitive steps, computed

The premises of the expression rules that are relations on values, as functions. Main
declarations: `literalValue?`, `integerLiteralValue?`, `unaryValue?`, `binaryValue?`,
`binaryPanic?`, `shortCircuit?`, `packValues`, `builtinValue?`, `builtinFault?`,
`lookupLocal?`, `readCell?`, `writeValue?`, `allocateCell` and `rootInitial?`, each with a
lemma that its result satisfies the relation.

Where `binaryValue?` is `none`, `binaryPanic?` gives the code of the operator's panic, and is
`none` on operands that have no primitive meaning. Equality is computed on unit, Booleans,
words, integers and byte strings of the same kind.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

/-! ## Literals -/

/-- The word of a literal whose type needs no resolution. -/
def literalValue? (literal : Syntax.CoreLiteralValue) : Option Value :=
  match numericLiteralValue? literal with
  | some raw => some (.word (Core.Word.ofNatModulo raw))
  | none => none

theorem literalValue?_sound {literal : Syntax.CoreLiteralValue} {value : Value}
    (found : literalValue? literal = some value) : LiteralConstructs literal value := by
  unfold literalValue? at found
  split at found
  · next raw decoded =>
      cases found
      exact .word (numericLiteralValue?_sound decoded)
  · cases found

/-- The value of a literal of this magnitude and sign at a builtin integer type. -/
def integerLiteralValueAt? (negative : Bool) (raw : Nat) : TypeSystem.Ty → Option Value
  | .constructor (.builtin .word) =>
      some (.word (if negative then negativeLiteralWord raw else Core.Word.ofNatModulo raw))
  | .constructor (.builtin .integer) =>
      some (.integer (if negative then -(Int.ofNat raw) else Int.ofNat raw))
  | .constructor (.builtin (.fixed type)) =>
      if negative then
        if raw ≤ type.minMagnitude then some (.word (negativeLiteralWord raw)) else none
      else if raw ≤ type.maxNat then some (.word (Core.Word.ofNatModulo raw)) else none
  | _ => none

/-- The value of a resolved integer literal: its spelling denotes the resolution's magnitude,
and the value is that magnitude at the resolution's type. -/
def integerLiteralValue? (literal : Syntax.CoreLiteralValue)
    (resolution : IntegerLiteralResolution) : Option Value :=
  match numericLiteralValue? literal with
  | some raw =>
      if raw = resolution.rawValue then integerLiteralValueAt? false raw resolution.targetType
      else none
  | none =>
      match negativeLiteralMagnitude? literal with
      | some raw =>
          if raw = resolution.rawValue then
            integerLiteralValueAt? true raw resolution.targetType
          else none
      | none => none

theorem integerLiteralValue?_sound {context : SourceSemantics.Context}
    {literal : Syntax.CoreLiteralValue} {resolution : IntegerLiteralResolution} {value : Value}
    (found : integerLiteralValue? literal resolution = some value)
    (proves : RequirementProves context resolution.requirement
      (ProgramSignatures.builtinIntPredicate resolution.targetType)) :
    ResolvedIntegerLiteralConstructs context literal resolution value := by
  obtain ⟨rawValue, targetType, requirement⟩ := resolution
  unfold integerLiteralValue? at found
  simp only at found proves
  split at found
  · next raw decoded =>
      have meaning := numericLiteralValue?_sound decoded
      split at found
      · next same =>
          cases same
          unfold integerLiteralValueAt? at found
          split at found
          · cases found
            exact .word meaning proves
          · cases found
            exact .integer meaning proves
          · next type =>
              simp only [Bool.false_eq_true, ↓reduceIte] at found
              split at found
              · next fits =>
                  cases found
                  exact .fixed meaning fits proves
              · cases found
          · cases found
      · cases found
  · split at found
    · next raw decoded =>
        have meaning := negativeLiteralMagnitude?_sound decoded
        split at found
        · next same =>
            cases same
            unfold integerLiteralValueAt? at found
            split at found
            · cases found
              exact .negativeWord meaning proves
            · cases found
              exact .negativeInteger meaning proves
            · next type =>
                simp only [↓reduceIte] at found
                split at found
                · next fits =>
                    cases found
                    exact .negativeFixed meaning fits proves
                · cases found
            · cases found
        · cases found
    · cases found

/-! ## The operand's fixed-width type -/

/-- The fixed-width integer type that a static type is, if it is one. -/
def fixedType? : Option TypeSystem.Ty → Option TypeSystem.FixedInteger
  | some (.constructor (.builtin (.fixed type))) => some type
  | _ => none

theorem fixedType?_eq_some {operandType : Option TypeSystem.Ty}
    {type : TypeSystem.FixedInteger} :
    fixedType? operandType = some type ↔ operandType = some (.fixed type) := by
  constructor
  · intro found
    unfold fixedType? at found
    split at found
    · cases found
      rfl
    · cases found
  · rintro rfl
    rfl

/-! ## Unary operators -/

/-- Whether the operator at this fixed-width type is the `~` that keeps the low bits. -/
def narrowBitNot (type : TypeSystem.FixedInteger) : Syntax.UnaryOp → Bool
  | .bitNot => !type.signed && decide (type.width ≠ .w256)
  | _ => false

theorem narrowBitNot_iff {type : TypeSystem.FixedInteger} {operator : Syntax.UnaryOp} :
    narrowBitNot type operator = true ↔ FixedNarrowBitNot type operator := by
  constructor
  · intro narrow
    cases operator <;> simp [narrowBitNot] at narrow
    exact .bitNot narrow.1 narrow.2
  · intro narrow
    cases narrow with
    | bitNot unsigned narrow => simp [narrowBitNot, unsigned, narrow]

/-- The primitive meaning of a unary operator. -/
def unaryPrimitiveValue? : Syntax.UnaryOp → Value → Option Value
  | .logicalNot, .bool operand => some (.bool (!operand))
  | .bitNot, .word operand => some (.word operand.bitNot)
  | .bitNot, .integer operand => some (.integer (~~~operand))
  | _, _ => none

theorem unaryPrimitiveValue?_sound {operator : Syntax.UnaryOp} {input output : Value}
    (found : unaryPrimitiveValue? operator input = some output) :
    UnaryPrimitiveApplies operator input output := by
  unfold unaryPrimitiveValue? at found
  split at found <;> cases found <;> constructor

/-- A unary operator on a value whose static type is `operandType`. -/
def unaryValue? (operandType : Option TypeSystem.Ty) (operator : Syntax.UnaryOp)
    (input : Value) : Option Value :=
  match fixedType? operandType with
  | some type =>
      if narrowBitNot type operator = true then
        match input with
        | .word operand => some (.word (operand.bitNot.bitAnd (fixedLowMask type)))
        | _ => none
      else unaryPrimitiveValue? operator input
  | none => unaryPrimitiveValue? operator input

theorem unaryValue?_sound {operandType : Option TypeSystem.Ty} {operator : Syntax.UnaryOp}
    {input output : Value}
    (found : unaryValue? operandType operator input = some output) :
    UnaryValueApplies operandType operator input output := by
  unfold unaryValue? at found
  split at found
  · next type fixed =>
      have operand := fixedType?_eq_some.mp fixed
      split at found
      · next narrow =>
          split at found
          · cases found
            cases narrowBitNot_iff.mp narrow with
            | bitNot unsigned narrowWidth =>
                exact .fixed operand (.narrowBitNot unsigned narrowWidth _)
          · cases found
      · next plain =>
          refine .primitive ?_ (unaryPrimitiveValue?_sound found)
          intro other otherOperand own
          rw [operand] at otherOperand
          cases otherOperand
          exact plain (narrowBitNot_iff.mpr own)
  · next notFixed =>
      refine .primitive ?_ (unaryPrimitiveValue?_sound found)
      intro other otherOperand _
      rw [fixedType?_eq_some.mpr otherOperand] at notFixed
      cases notFixed

/-! ## Binary operators -/

/-- The result of a lazy operator that its left value decides. -/
def shortCircuit? : Syntax.BinaryOp → Value → Option Value
  | .logicalAnd, .bool false => some (.bool false)
  | .logicalOr, .bool true => some (.bool true)
  | _, _ => none

theorem shortCircuit?_sound {operator : Syntax.BinaryOp} {left result : Value}
    (found : shortCircuit? operator left = some result) :
    ShortCircuits operator left result := by
  unfold shortCircuit? at found
  split at found <;> cases found <;> constructor

/-- Whether the operator evaluates its right operand after this left value. -/
def evaluatesRight : Syntax.BinaryOp → Value → Bool
  | .logicalAnd, left =>
      match left with
      | .bool true => true
      | _ => false
  | .logicalOr, left =>
      match left with
      | .bool false => true
      | _ => false
  | _, _ => true

theorem evaluatesRight_sound {operator : Syntax.BinaryOp} {left : Value}
    (accepted : evaluatesRight operator left = true) :
    EvaluatesRightOperand operator left := by
  unfold evaluatesRight at accepted
  split at accepted
  · split at accepted
    · exact .andTrue
    · cases accepted
  · split at accepted
    · exact .orFalse
    · cases accepted
  · next notAnd notOr =>
      cases operator <;>
        first
        | exact .strict (by constructor)
        | exact .panicking (by constructor)
        | exact absurd rfl notAnd
        | exact absurd rfl notOr

/-- Equality of two values of the same scalar kind. -/
def scalarEqual? : Value → Value → Option Bool
  | .unit, .unit => some true
  | .bool left, .bool right => some (decide (left = right))
  | .word left, .word right => some (decide (left = right))
  | .integer left, .integer right => some (decide (left = right))
  | .string left, .string right => some (decide (left = right))
  | _, _ => none

theorem scalarEqual?_true {left right : Value} (found : scalarEqual? left right = some true) :
    ValueEquivalent left right := by
  unfold scalarEqual? at found
  split at found
  · exact ⟨rfl, .unit⟩
  · simp only [Option.some.injEq, decide_eq_true_eq] at found
    exact ⟨by rw [found], .bool _⟩
  · simp only [Option.some.injEq, decide_eq_true_eq] at found
    exact ⟨by rw [found], .word _⟩
  · simp only [Option.some.injEq, decide_eq_true_eq] at found
    exact ⟨by rw [found], .integer _⟩
  · simp only [Option.some.injEq, decide_eq_true_eq] at found
    exact ⟨by rw [found], .string _⟩
  · cases found

theorem scalarEqual?_false {left right : Value} (found : scalarEqual? left right = some false) :
    ¬ ValueEquivalent left right := by
  unfold scalarEqual? at found
  rintro ⟨same, _⟩
  split at found
  · cases found
  all_goals first
    | cases found
    | (simp only [Option.some.injEq, decide_eq_false_iff_not] at found
       cases same
       exact found rfl)

/-- The primitive meaning of an operator on two words. -/
def wordBinaryValue? : Syntax.BinaryOp → Core.Word → Core.Word → Option Value
  | .multiply, left, right => some (.word (left.mul right))
  | .divide, left, right => some (.word (left.udiv right))
  | .modulo, left, right => some (.word (left.umod right))
  | .add, left, right => some (.word (left.add right))
  | .subtract, left, right => some (.word (left.sub right))
  | .shiftLeft, value, amount => some (.word (value.shiftLeft amount))
  | .shiftRight, value, amount => some (.word (value.shiftRight amount))
  | .uncheckedAdd, left, right => some (.word (left.add right))
  | .uncheckedSubtract, left, right => some (.word (left.sub right))
  | .uncheckedMultiply, left, right => some (.word (left.mul right))
  | .uncheckedDivide, left, right =>
      if right ≠ Core.Word.zero then some (.word (left.udiv right)) else none
  | .uncheckedModulo, left, right =>
      if right ≠ Core.Word.zero then some (.word (left.umod right)) else none
  | .bitAnd, left, right => some (.word (left.bitAnd right))
  | .bitXor, left, right => some (.word (left.bitXor right))
  | .bitOr, left, right => some (.word (left.bitOr right))
  | .less, left, right => some (.bool (decide (left < right)))
  | .greater, left, right => some (.bool (decide (left > right)))
  | .lessEqual, left, right => some (.bool (decide (left ≤ right)))
  | .greaterEqual, left, right => some (.bool (decide (left ≥ right)))
  | _, _, _ => none

theorem wordBinaryValue?_sound {operator : Syntax.BinaryOp} {left right : Core.Word}
    {output : Value} (found : wordBinaryValue? operator left right = some output) :
    BinaryPrimitiveApplies operator (.word left) (.word right) output := by
  unfold wordBinaryValue? at found
  split at found
  all_goals first
    | (cases found; constructor; done)
    | (split at found
       · next nonzero =>
           cases found
           first
             | exact .wordUncheckedDivide _ _ nonzero
             | exact .wordUncheckedModulo _ _ nonzero
       · cases found)
    | cases found

/-- The primitive meaning of an operator on two integers. -/
def integerBinaryValue? : Syntax.BinaryOp → Int → Int → Option Value
  | .multiply, left, right => some (.integer (left * right))
  | .divide, left, right => some (.integer (if right = 0 then 0 else left / right))
  | .modulo, left, right => some (.integer (if right = 0 then 0 else left % right))
  | .add, left, right => some (.integer (left + right))
  | .subtract, left, right => some (.integer (left - right))
  | .bitAnd, left, right => some (.integer (Dynamic.integerBitAnd left right))
  | .bitXor, left, right => some (.integer (Dynamic.integerBitXor left right))
  | .bitOr, left, right => some (.integer (Dynamic.integerBitOr left right))
  | .less, left, right => some (.bool (decide (left < right)))
  | .greater, left, right => some (.bool (decide (left > right)))
  | .lessEqual, left, right => some (.bool (decide (left ≤ right)))
  | .greaterEqual, left, right => some (.bool (decide (left ≥ right)))
  | _, _, _ => none

theorem integerBinaryValue?_sound {operator : Syntax.BinaryOp} {left right : Int}
    {output : Value} (found : integerBinaryValue? operator left right = some output) :
    BinaryPrimitiveApplies operator (.integer left) (.integer right) output := by
  unfold integerBinaryValue? at found
  split at found
  · cases found
    exact .integerMultiply _ _
  · cases found
    split
    · next zero =>
        cases zero
        exact .integerDivideZero _
    · next nonzero => exact .integerDivide _ _ nonzero
  · cases found
    split
    · next zero =>
        cases zero
        exact .integerModuloZero _
    · next nonzero => exact .integerModulo _ _ nonzero
  all_goals first
    | (cases found; constructor; done)
    | cases found

/-- The primitive meaning of a binary operator that evaluates both operands. -/
def binaryPrimitiveValue? (operator : Syntax.BinaryOp) (left right : Value) : Option Value :=
  match operator with
  | .equal =>
      match scalarEqual? left right with
      | some same => some (.bool same)
      | none => none
  | .notEqual =>
      match scalarEqual? left right with
      | some same => some (.bool (!same))
      | none => none
  | .logicalAnd =>
      match left, right with
      | .bool left, .bool right => some (.bool (left && right))
      | _, _ => none
  | .logicalOr =>
      match left, right with
      | .bool left, .bool right => some (.bool (left || right))
      | _, _ => none
  | operator =>
      match left, right with
      | .word left, .word right => wordBinaryValue? operator left right
      | .integer left, .integer right => integerBinaryValue? operator left right
      | _, _ => none

theorem binaryPrimitiveValue?_sound {operator : Syntax.BinaryOp} {left right output : Value}
    (found : binaryPrimitiveValue? operator left right = some output) :
    BinaryPrimitiveApplies operator left right output := by
  unfold binaryPrimitiveValue? at found
  split at found
  · split at found
    · next same equal =>
        cases found
        cases same with
        | true => exact .equalTrue (scalarEqual?_true equal)
        | false => exact .equalFalse (scalarEqual?_false equal)
    · cases found
  · split at found
    · next same equal =>
        cases found
        cases same with
        | true => exact .notEqualFalse (scalarEqual?_true equal)
        | false => exact .notEqualTrue (scalarEqual?_false equal)
    · cases found
  · split at found
    · cases found
      exact .logicalAnd _ _
    · cases found
  · split at found
    · cases found
      exact .logicalOr _ _
    · cases found
  · split at found
    · exact wordBinaryValue?_sound found
    · exact integerBinaryValue?_sound found
    · cases found

/-- Whether the operator's meaning at this fixed-width type is the type's own. -/
def fixedBinaryOwn (type : TypeSystem.FixedInteger) : Syntax.BinaryOp → Bool
  | .less | .greater | .lessEqual | .greaterEqual => type.signed
  | .add | .subtract | .multiply | .divide | .modulo => true
  | .uncheckedAdd | .uncheckedSubtract | .uncheckedMultiply => true
  | .uncheckedDivide | .uncheckedModulo | .shiftLeft | .shiftRight => true
  | _ => false

theorem fixedBinaryOwn_iff {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp} :
    fixedBinaryOwn type operator = true ↔ FixedBinaryOwn type operator := by
  constructor
  · intro own
    cases operator <;> simp only [fixedBinaryOwn] at own <;>
      first
      | (constructor; done)
      | (constructor; exact own)
      | cases own
  · intro own
    cases own <;> simp [fixedBinaryOwn, *]

/-- Checked `+`, `-` or `*` at a fixed-width type, where its result is in range. -/
def fixedChecked (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Option Value :=
  if FixedInRange type (checkedResult operator (fixedValue type left) (fixedValue type right))
  then
    some (.word (Core.Word.ofIntModulo
      (checkedResult operator (fixedValue type left) (fixedValue type right))))
  else none

/-- Checked `/` or `%` at a fixed-width type, on a divisor that is not zero and where its
result is in range. -/
def fixedDivision (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Option Value :=
  if right ≠ Core.Word.zero ∧
    FixedInRange type (divisionResult operator (fixedValue type left) (fixedValue type right))
  then
    some (.word (Core.Word.ofIntModulo
      (divisionResult operator (fixedValue type left) (fixedValue type right))))
  else none

/-- Unchecked `+`, `-` or `*` at a fixed-width type. -/
def fixedUnchecked (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Value :=
  .word (Core.Word.ofIntModulo
    (fixedWrap type (uncheckedResult operator (fixedValue type left) (fixedValue type right))))

/-- Unchecked `/` or `%` at a fixed-width type, on a divisor that is not zero. -/
def fixedUncheckedDivision (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Option Value :=
  if right ≠ Core.Word.zero then
    some (.word (Core.Word.ofIntModulo (fixedWrap type
      (uncheckedDivisionResult operator (fixedValue type left) (fixedValue type right)))))
  else none

/-- The meaning of an operator that is a fixed-width type's own, on two words. -/
def fixedWordValue? (type : TypeSystem.FixedInteger) :
    Syntax.BinaryOp → Core.Word → Core.Word → Option Value
  | .less, left, right =>
      if type.signed = true then some (.bool (decide (wordSigned left < wordSigned right)))
      else none
  | .greater, left, right =>
      if type.signed = true then some (.bool (decide (wordSigned left > wordSigned right)))
      else none
  | .lessEqual, left, right =>
      if type.signed = true then some (.bool (decide (wordSigned left ≤ wordSigned right)))
      else none
  | .greaterEqual, left, right =>
      if type.signed = true then some (.bool (decide (wordSigned left ≥ wordSigned right)))
      else none
  | .add, left, right => fixedChecked type .add left right
  | .subtract, left, right => fixedChecked type .subtract left right
  | .multiply, left, right => fixedChecked type .multiply left right
  | .divide, left, right => fixedDivision type .divide left right
  | .modulo, left, right => fixedDivision type .modulo left right
  | .uncheckedAdd, left, right => some (fixedUnchecked type .uncheckedAdd left right)
  | .uncheckedSubtract, left, right => some (fixedUnchecked type .uncheckedSubtract left right)
  | .uncheckedMultiply, left, right => some (fixedUnchecked type .uncheckedMultiply left right)
  | .uncheckedDivide, left, right => fixedUncheckedDivision type .uncheckedDivide left right
  | .uncheckedModulo, left, right => fixedUncheckedDivision type .uncheckedModulo left right
  | .shiftLeft, left, right =>
      some (.word (Core.Word.ofIntModulo
        (fixedWrap type (fixedValue type (left.shiftLeft right)))))
  | .shiftRight, left, right =>
      some (.word
        (if type.signed then left.shiftArithmeticRight right else left.shiftRight right))
  | _, _, _ => none

theorem fixedChecked_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {output : Value} (kind : FixedCheckedArithmetic operator)
    (found : fixedChecked type operator left right = some output) :
    FixedBinaryApplies type operator (.word left) (.word right) output := by
  unfold fixedChecked at found
  split at found
  · next inRange =>
      cases found
      exact .checked kind _ _ inRange
  · cases found

theorem fixedDivision_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {output : Value} (kind : FixedCheckedDivision operator)
    (found : fixedDivision type operator left right = some output) :
    FixedBinaryApplies type operator (.word left) (.word right) output := by
  unfold fixedDivision at found
  split at found
  · next accepted =>
      cases found
      exact .division kind _ _ accepted.1 accepted.2
  · cases found

theorem fixedUncheckedDivision_sound {type : TypeSystem.FixedInteger}
    {operator : Syntax.BinaryOp} {left right : Core.Word} {output : Value}
    (kind : FixedUncheckedDivision operator)
    (found : fixedUncheckedDivision type operator left right = some output) :
    FixedBinaryApplies type operator (.word left) (.word right) output := by
  unfold fixedUncheckedDivision at found
  split at found
  · next nonzero =>
      cases found
      exact .uncheckedDivision kind _ _ nonzero
  · cases found

theorem fixedWordValue?_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {output : Value}
    (found : fixedWordValue? type operator left right = some output) :
    FixedBinaryApplies type operator (.word left) (.word right) output := by
  unfold fixedWordValue? at found
  split at found
  all_goals first
    | exact fixedChecked_sound (by constructor) found
    | exact fixedDivision_sound (by constructor) found
    | exact fixedUncheckedDivision_sound (by constructor) found
    | (cases found; exact .unchecked (by constructor) _ _)
    | (cases found; exact .shiftLeft _ _)
    | (cases found; exact .shiftRight _ _)
    | (split at found
       · next signed =>
           cases found
           first
             | exact .signedLess signed _ _
             | exact .signedGreater signed _ _
             | exact .signedLessEqual signed _ _
             | exact .signedGreaterEqual signed _ _
       · cases found)
    | cases found

/-- A binary operator on two values whose static type is `operandType`: the fixed-width
type's own meaning where the type has one for the operator, and the primitive meaning
otherwise. -/
def binaryValue? (operandType : Option TypeSystem.Ty) (operator : Syntax.BinaryOp)
    (left right : Value) : Option Value :=
  match fixedType? operandType with
  | some type =>
      if fixedBinaryOwn type operator = true then
        match left, right with
        | .word left, .word right => fixedWordValue? type operator left right
        | _, _ => none
      else binaryPrimitiveValue? operator left right
  | none => binaryPrimitiveValue? operator left right

theorem binaryValue?_sound {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp}
    {left right output : Value}
    (found : binaryValue? operandType operator left right = some output) :
    BinaryValueApplies operandType operator left right output := by
  unfold binaryValue? at found
  split at found
  · next type fixed =>
      have operand := fixedType?_eq_some.mp fixed
      split at found
      · split at found
        · exact .fixed operand (fixedWordValue?_sound found)
        · cases found
      · next plain =>
          refine .primitive ?_ (binaryPrimitiveValue?_sound found)
          intro other otherOperand own
          rw [operand] at otherOperand
          cases otherOperand
          exact plain (fixedBinaryOwn_iff.mpr own)
  · next notFixed =>
      refine .primitive ?_ (binaryPrimitiveValue?_sound found)
      intro other otherOperand _
      rw [fixedType?_eq_some.mpr otherOperand] at notFixed
      cases notFixed

/-! ## Panics of binary operators -/

/-- The panic of a primitive operator: an unchecked division of a word by zero. -/
def primitivePanic? : Syntax.BinaryOp → Value → Value → Option UInt8
  | .uncheckedDivide, .word _, .word right => if right = Core.Word.zero then some 0x12 else none
  | .uncheckedModulo, .word _, .word right => if right = Core.Word.zero then some 0x12 else none
  | _, _, _ => none

theorem primitivePanic?_sound {operator : Syntax.BinaryOp} {left right : Value} {code : UInt8}
    (found : primitivePanic? operator left right = some code) :
    BinaryPrimitivePanics operator left right code := by
  unfold primitivePanic? at found
  split at found
  · split at found
    · next zero =>
        cases found
        subst zero
        exact .wordUncheckedDivide _
    · cases found
  · split at found
    · next zero =>
        cases found
        subst zero
        exact .wordUncheckedModulo _
    · cases found
  · cases found

/-- The panic of checked `+`, `-` or `*` at a fixed-width type: a result out of range. -/
def fixedCheckedPanic? (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Option UInt8 :=
  if FixedInRange type (checkedResult operator (fixedValue type left) (fixedValue type right))
  then none else some 0x11

/-- The panic of checked `/` or `%` at a fixed-width type: a zero divisor, or a result out of
range. -/
def fixedDivisionPanic? (type : TypeSystem.FixedInteger) (operator : Syntax.BinaryOp)
    (left right : Core.Word) : Option UInt8 :=
  if right = Core.Word.zero then some 0x12
  else if
    FixedInRange type (divisionResult operator (fixedValue type left) (fixedValue type right))
  then none
  else some 0x11

/-- The panic of an operator that is a fixed-width type's own, on two words. -/
def fixedPanic? (type : TypeSystem.FixedInteger) :
    Syntax.BinaryOp → Core.Word → Core.Word → Option UInt8
  | .add, left, right => fixedCheckedPanic? type .add left right
  | .subtract, left, right => fixedCheckedPanic? type .subtract left right
  | .multiply, left, right => fixedCheckedPanic? type .multiply left right
  | .divide, left, right => fixedDivisionPanic? type .divide left right
  | .modulo, left, right => fixedDivisionPanic? type .modulo left right
  | _, _, _ => none

theorem fixedCheckedPanic?_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {code : UInt8} (kind : FixedCheckedArithmetic operator)
    (found : fixedCheckedPanic? type operator left right = some code) :
    FixedBinaryPanics type operator (.word left) (.word right) code := by
  unfold fixedCheckedPanic? at found
  split at found
  · cases found
  · next outside =>
      cases found
      exact .overflow kind _ _ outside

theorem fixedDivisionPanic?_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {code : UInt8} (kind : FixedCheckedDivision operator)
    (found : fixedDivisionPanic? type operator left right = some code) :
    FixedBinaryPanics type operator (.word left) (.word right) code := by
  unfold fixedDivisionPanic? at found
  split at found
  · next zero =>
      cases found
      subst zero
      exact .divisionByZero kind _
  · next nonzero =>
      split at found
      · cases found
      · next outside =>
          cases found
          exact .divisionOverflow kind _ _ nonzero outside

theorem fixedPanic?_sound {type : TypeSystem.FixedInteger} {operator : Syntax.BinaryOp}
    {left right : Core.Word} {code : UInt8}
    (found : fixedPanic? type operator left right = some code) :
    FixedBinaryPanics type operator (.word left) (.word right) code := by
  unfold fixedPanic? at found
  split at found
  all_goals first
    | exact fixedCheckedPanic?_sound (by constructor) found
    | exact fixedDivisionPanic?_sound (by constructor) found
    | cases found

/-- The code of the panic of a binary operator on two values whose static type is
`operandType`: the primitive operator's, or the fixed-width type's own. `none` where the
operator has a value, and where its operands have no primitive meaning. -/
def binaryPanic? (operandType : Option TypeSystem.Ty) (operator : Syntax.BinaryOp)
    (left right : Value) : Option UInt8 :=
  match primitivePanic? operator left right with
  | some code => some code
  | none =>
      match fixedType? operandType, left, right with
      | some type, .word left, .word right => fixedPanic? type operator left right
      | _, _, _ => none

theorem binaryPanic?_sound {operandType : Option TypeSystem.Ty} {operator : Syntax.BinaryOp}
    {left right : Value} {code : UInt8}
    (found : binaryPanic? operandType operator left right = some code) :
    BinaryValuePanics operandType operator left right code := by
  unfold binaryPanic? at found
  split at found
  · next primitive =>
      cases found
      exact .primitive (primitivePanic?_sound primitive)
  · next noPrimitive =>
      split at found
      · next fixed =>
          exact .fixed (fixedType?_eq_some.mp fixed) (fixedPanic?_sound found)
      · cases found

/-! ## Builtin functions -/

/-- The result of a builtin function on its arguments. -/
def builtinValue? : BuiltinFunctionId → List Value → Option Value
  | .integerSub, [.integer left, .integer right] => some (.integer (left - right))
  | .wordFromInteger, [.integer value] => some (.word (Core.Word.ofIntModulo value))
  | .integerAdd, [.integer left, .integer right] => some (.integer (left + right))
  | .integerEq, [.integer left, .integer right] => some (.bool (decide (left = right)))
  | .integerLt, [.integer left, .integer right] => some (.bool (decide (left < right)))
  | .integerMul, [.integer left, .integer right] => some (.integer (left * right))
  | .wordToInteger, [.word value] => some (.integer (Int.ofNat value.val))
  | .fixedFromWord type, [.word value] =>
      if type.canonical value.val = true then some (.word value) else none
  | .fixedToWord type, [.word value] =>
      if type.canonical value.val = true then some (.word value) else none
  | .wordIdentity, [.word value] => some (.word value)
  | .wordOpcode op, arguments => wordOpcodeValue op arguments
  | _, _ => none

theorem builtinValue?_sound {function : BuiltinFunctionId} {arguments : List Value}
    {result : Value} (found : builtinValue? function arguments = some result) :
    BuiltinApplies function arguments result := by
  unfold builtinValue? at found
  split at found
  all_goals first
    | exact .wordOpcode found
    | (cases found; constructor; done)
    | (split at found
       · next canonical =>
           cases found
           first
             | exact .fixedFromWord canonical
             | exact .fixedToWord canonical
       · cases found)
    | cases found

/-- The fault of a builtin function on its arguments: a conversion of a word that is not
canonical for its type, and `panic` at a code below 256. -/
def builtinFault? : BuiltinFunctionId → List Value → Option SemanticFault
  | .fixedFromWord type, [.word value] =>
      if type.canonical value.val = false then some .dirtyHigherBitsForInteger else none
  | .panic, [.word code] =>
      if code.val < 256 then some (.panic (UInt8.ofNat code.val)) else none
  | _, _ => none

theorem builtinFault?_sound {function : BuiltinFunctionId} {arguments : List Value}
    {reason : SemanticFault} (found : builtinFault? function arguments = some reason) :
    BuiltinFaults function arguments reason := by
  unfold builtinFault? at found
  split at found
  · split at found
    · next dirty =>
        cases found
        exact .fixedFromWord dirty
    · cases found
  · split at found
    · next small =>
        cases found
        exact .panic small
    · cases found
  · cases found

/-! ## Tuples and members -/

/-- The value of a tuple of these values. -/
def packValues : List Value → Value
  | [] => .unit
  | [value] => value
  | first :: second :: rest => .product first (packValues (second :: rest))

theorem packValues_packs : ∀ values : List Value, ValuesPack values (packValues values)
  | [] => .nil
  | [value] => .singleton value
  | _ :: second :: rest => .cons (packValues_packs (second :: rest))

theorem valueAt_of_getElem? :
    ∀ {values : List Value} {index : Nat} {value : Value},
      values[index]? = some value → ValueAt values index value
  | [], _, _, found => by cases found
  | _ :: _, 0, _, found => by
      cases found
      exact .head
  | _ :: rest, index + 1, _, found => .tail (valueAt_of_getElem? (values := rest) found)

/-! ## Locals and cells -/

/-- The location of a local: the first binding of its identity. -/
def lookupLocal? : Environment → Resolved.LocalId → Option Location
  | [], _ => none
  | (candidate, location) :: rest, id =>
      if candidate = id then some location else lookupLocal? rest id

theorem lookupLocal?_sound :
    ∀ {environment : Environment} {id : Resolved.LocalId} {location : Location},
      lookupLocal? environment id = some location → Environment.LooksUp environment id location
  | [], _, _, found => by cases found
  | (candidate, bound) :: rest, id, location, found => by
      rw [lookupLocal?] at found
      split at found
      · next same =>
          cases found
          cases same
          exact .head
      · next different => exact .tail different (lookupLocal?_sound found)

theorem cellAt_of_getElem? :
    ∀ {cells : List Cell} {index : Nat} {cell : Cell},
      cells[index]? = some cell → Heap.CellAt cells index cell
  | [], _, _, found => by cases found
  | _ :: _, 0, _, found => by
      cases found
      exact .head
  | _ :: rest, index + 1, _, found => .tail (cellAt_of_getElem? (cells := rest) found)

/-- The cell at a location. -/
def readCell? (heap : Heap) (location : Location) : Option Cell :=
  heap.cells[location.index]?

theorem readCell?_sound {heap : Heap} {location : Location} {cell : Cell}
    (found : readCell? heap location = some cell) : Heap.Reads heap location cell :=
  .intro (cellAt_of_getElem? found)

/-- The cell at a location after a heap's own cells: a proof by unfolding reads the cells
that a run has allocated with this law, from a heap that is a variable. -/
theorem readCell?_fresh (heap : Heap) (fresh : List Cell) (offset : Nat) :
    readCell? { heap with cells := heap.cells ++ fresh } ⟨heap.cells.length + offset⟩ =
      fresh[offset]? := by
  rw [readCell?, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem readCell?_fresh_zero (heap : Heap) (fresh : List Cell) :
    readCell? { heap with cells := heap.cells ++ fresh } ⟨heap.cells.length⟩ = fresh[0]? :=
  readCell?_fresh heap fresh 0

theorem cellsWrite_set :
    ∀ {cells : List Cell} {index : Nat} {previous : Cell} (replacement : Cell),
      cells[index]? = some previous →
        Heap.CellsWrite cells index replacement (cells.set index replacement)
  | [], _, _, _, found => by cases found
  | _ :: _, 0, _, _, _ => .head
  | _ :: rest, index + 1, _, replacement, found =>
      .tail (cellsWrite_set (cells := rest) replacement found)

/-- The heap after writing the optional value of the cell at a location. -/
def writeValue? (heap : Heap) (location : Location) (value : Option Value) : Option Heap :=
  match heap.cells[location.index]? with
  | some previous =>
      some { heap with
        cells := heap.cells.set location.index { previous with value := value } }
  | none => none

theorem writeValue?_sound {heap after : Heap} {location : Location} {value : Option Value}
    (found : writeValue? heap location value = some after) :
    Heap.Writes heap location value after := by
  unfold writeValue? at found
  split at found
  · next previous read =>
      cases found
      exact .intro (.intro (cellAt_of_getElem? read)) (cellsWrite_set _ read)
  · cases found

/-- The location of a new cell and the heap that holds it. -/
def allocateCell (heap : Heap) (type : TypeSystem.Ty) (value : Option Value) : Location × Heap :=
  (⟨heap.cells.length⟩,
    { heap with cells := heap.cells ++ [({ type := type, value := value } : Cell)] })

/-- A write at a location after a heap's own cells: the cells that a run has allocated, with
the value of the one at the offset replaced. -/
theorem writeValue?_fresh (heap : Heap) (fresh : List Cell) (offset : Nat)
    (value : Option Value) :
    writeValue? { heap with cells := heap.cells ++ fresh } ⟨heap.cells.length + offset⟩ value =
      fresh[offset]?.map fun previous =>
        { heap with
          cells := heap.cells ++ fresh.set offset { previous with value := value } } := by
  unfold writeValue?
  simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  cases fresh[offset]? with
  | none => rfl
  | some previous =>
      simp only [Option.map_some, List.set_append_right _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]

theorem writeValue?_fresh_zero (heap : Heap) (fresh : List Cell) (value : Option Value) :
    writeValue? { heap with cells := heap.cells ++ fresh } ⟨heap.cells.length⟩ value =
      fresh[0]?.map fun previous =>
        { heap with cells := heap.cells ++ fresh.set 0 { previous with value := value } } :=
  writeValue?_fresh heap fresh 0 value

/-- `writeValue?_fresh` for a heap given by its cells and EVM state: a write to a body's own cell
after a callee changed the state. -/
theorem writeValue?_fresh_at (cells fresh : List Cell) (s : Evm.State) (offset : Nat)
    (value : Option Value) :
    writeValue? { cells := cells ++ fresh, evm := s } ⟨cells.length + offset⟩ value =
      fresh[offset]?.map fun previous =>
        { cells := cells ++ fresh.set offset { previous with value := value }, evm := s } :=
  writeValue?_fresh ⟨cells, s⟩ fresh offset value

theorem writeValue?_fresh_at_zero (cells fresh : List Cell) (s : Evm.State) (value : Option Value) :
    writeValue? { cells := cells ++ fresh, evm := s } ⟨cells.length⟩ value =
      fresh[0]?.map fun previous =>
        { cells := cells ++ fresh.set 0 { previous with value := value }, evm := s } :=
  writeValue?_fresh ⟨cells, s⟩ fresh 0 value

theorem allocateCell_allocates (heap : Heap) (type : TypeSystem.Ty) (value : Option Value) :
    Heap.Allocates heap type value (allocateCell heap type value).1
      (allocateCell heap type value).2 :=
  .append

/-- The value that the root of a place has in its cell: the cell's value, or the empty mapping
of a mapping's cell without one. `none` for a cell that holds a generalized closure. -/
def rootInitial? (cell : Cell) : Option (Option Value) :=
  if cell.generalized.isNone then
    match cell.value, cell.type with
    | some value, _ => some (some value)
    | none, .mapping keyType valueType => some (some (.mapping keyType valueType []))
    | none, _ => some none
  else none

theorem rootInitial?_sound {cell : Cell} {initial : Option Value}
    (found : rootInitial? cell = some initial) : RootInitialValue cell initial := by
  obtain ⟨type, value, generalized⟩ := cell
  unfold rootInitial? at found
  split at found
  · next plain =>
      cases Option.isNone_iff_eq_none.mp plain
      split at found
      · next valueEq =>
          cases found
          cases valueEq
          exact .initialized
      · next valueEq typeEq =>
          cases found
          cases valueEq
          cases typeEq
          exact .emptyMapping _ _
      · next valueEq notMapping =>
          cases found
          cases valueEq
          refine .uninitialized ?_
          rintro ⟨keyType, valueType, typeEq⟩
          exact notMapping keyType valueType typeEq
  · cases found

end Solcore.Prove.Eval
