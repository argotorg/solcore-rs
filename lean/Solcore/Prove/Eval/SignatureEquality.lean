import Solcore.Frontend.ProgramSignatures

/-!
# Equality of program signatures, decided

A closure's frame states that the closure's context is at the program's signatures
(`ClosureFrame.signatures`), so the evaluator decides an equality of `ProgramSignatures`
(`closureFrameOK`). The signatures keep their declarations' syntax, and Lean derives
`DecidableEq` for no nested inductive type. The nested syntax types (types, Yul, terms) decide
it here by structural recursion, one function for each type and for each container that holds
one: the first value's constructor selects the alternative, its `.elim` eliminator takes the
second value at the same constructor index, and the constructor's `injEq` reduces equality to
the fields'. The other syntax types and the signatures derive it.

A proof about a program never runs this decision: it states the signatures by `rfl`
(`closureFrameOK_of`).
-/

namespace Solcore.Syntax.DecideEquality

open Solcore.Syntax

mutual

def typeExprValue (a b : TypeExprValue) : Decidable (a = b) :=
  match a with
  | .named a0 a1 =>
    if h : b.ctorIdx = 0 then
      @TypeExprValue.named.elim (fun b => Decidable (TypeExprValue.named a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := option_nonemptyDelimitedList_located_typeExprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (TypeExprValue.named.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .mapping a0 a1 a2 a3 =>
    if h : b.ctorIdx = 1 then
      @TypeExprValue.mapping.elim (fun b => Decidable (TypeExprValue.mapping a0 a1 a2 a3 = b)) b h
          fun b0 b1 b2 b3 =>
        let _ := located_typeExprValue a2 b2;
        let _ := located_typeExprValue a3 b3;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)
            (Iff.of_eq (TypeExprValue.mapping.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .proxy a0 a1 =>
    if h : b.ctorIdx = 2 then
      @TypeExprValue.proxy.elim (fun b => Decidable (TypeExprValue.proxy a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_typeExprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (TypeExprValue.proxy.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .function a0 a1 a2 =>
    if h : b.ctorIdx = 3 then
      @TypeExprValue.function.elim (fun b => Decidable (TypeExprValue.function a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := delimitedList_located_typeExprValue a1 b1;
        let _ := option_delimitedList_located_typeExprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (TypeExprValue.function.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .comptime a0 a1 a2 =>
    if h : b.ctorIdx = 4 then
      @TypeExprValue.comptime.elim (fun b => Decidable (TypeExprValue.comptime a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_typeExprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (TypeExprValue.comptime.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .tuple a0 =>
    if h : b.ctorIdx = 5 then
      @TypeExprValue.tuple.elim (fun b => Decidable (TypeExprValue.tuple a0 = b)) b h fun b0 =>
        let _ := list_located_typeExprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (TypeExprValue.tuple.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .array a0 a1 =>
    if h : b.ctorIdx = 6 then
      @TypeExprValue.array.elim (fun b => Decidable (TypeExprValue.array a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_typeExprValue a0 b0;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (TypeExprValue.array.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 7 then
      @TypeExprValue.error.elim (fun b => Decidable (TypeExprValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def option_nonemptyDelimitedList_located_typeExprValue :
    (a b : Option (NonemptyDelimitedList (Located TypeExprValue))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := nonemptyDelimitedList_located_typeExprValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def located_typeExprValue : (a b : Located TypeExprValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := typeExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def delimitedList_located_typeExprValue :
    (a b : DelimitedList (Located TypeExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_typeExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (DelimitedList.mk.injEq ..).symm)

def option_delimitedList_located_typeExprValue :
    (a b : Option (DelimitedList (Located TypeExprValue))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := delimitedList_located_typeExprValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def list_located_typeExprValue : (a b : List (Located TypeExprValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_typeExprValue x y;
    let _ := list_located_typeExprValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def nonemptyDelimitedList_located_typeExprValue :
    (a b : NonemptyDelimitedList (Located TypeExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := nonemptyList_located_typeExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyDelimitedList.mk.injEq ..).symm)

def nonemptyList_located_typeExprValue :
    (a b : NonemptyList (Located TypeExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := located_typeExprValue a0 b0;
    let _ := list_located_typeExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyList.mk.injEq ..).symm)

end

instance : DecidableEq TypeExprValue := typeExprValue

deriving instance DecidableEq for Predicate

deriving instance DecidableEq for FunctionParameterValue

deriving instance DecidableEq for LambdaParameterValue

deriving instance DecidableEq for WhereClause

mutual

def yulExprValue (a b : YulExprValue) : Decidable (a = b) :=
  match a with
  | .literal a0 =>
    if h : b.ctorIdx = 0 then
      @YulExprValue.literal.elim (fun b => Decidable (YulExprValue.literal a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (YulExprValue.literal.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .identifier a0 =>
    if h : b.ctorIdx = 1 then
      @YulExprValue.identifier.elim (fun b => Decidable (YulExprValue.identifier a0 = b)) b h
          fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (YulExprValue.identifier.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .call a0 a1 =>
    if h : b.ctorIdx = 2 then
      @YulExprValue.call.elim (fun b => Decidable (YulExprValue.call a0 a1 = b)) b h fun b0 b1 =>
        let _ := delimitedList_located_yulExprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (YulExprValue.call.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 3 then
      @YulExprValue.error.elim (fun b => Decidable (YulExprValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def delimitedList_located_yulExprValue :
    (a b : DelimitedList (Located YulExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_yulExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (DelimitedList.mk.injEq ..).symm)

def list_located_yulExprValue : (a b : List (Located YulExprValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_yulExprValue x y;
    let _ := list_located_yulExprValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def located_yulExprValue : (a b : Located YulExprValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := yulExprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

end

instance : DecidableEq YulExprValue := yulExprValue

deriving instance DecidableEq for YulReturnClauseValue

mutual

def yulStmtValue (a b : YulStmtValue) : Decidable (a = b) :=
  match a with
  | .block a0 =>
    if h : b.ctorIdx = 0 then
      @YulStmtValue.block.elim (fun b => Decidable (YulStmtValue.block a0 = b)) b h fun b0 =>
        let _ := list_located_yulStmtValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (YulStmtValue.block.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .letDecl a0 a1 =>
    if h : b.ctorIdx = 1 then
      @YulStmtValue.letDecl.elim (fun b => Decidable (YulStmtValue.letDecl a0 a1 = b)) b h
          fun b0 b1 =>
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (YulStmtValue.letDecl.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assign a0 a1 =>
    if h : b.ctorIdx = 2 then
      @YulStmtValue.assign.elim (fun b => Decidable (YulStmtValue.assign a0 a1 = b)) b h
          fun b0 b1 =>
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (YulStmtValue.assign.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .expression a0 =>
    if h : b.ctorIdx = 3 then
      @YulStmtValue.expression.elim (fun b => Decidable (YulStmtValue.expression a0 = b)) b h
          fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (YulStmtValue.expression.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .ifThen a0 a1 =>
    if h : b.ctorIdx = 4 then
      @YulStmtValue.ifThen.elim (fun b => Decidable (YulStmtValue.ifThen a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := list_located_yulStmtValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (YulStmtValue.ifThen.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .forLoop a0 a1 a2 a3 =>
    if h : b.ctorIdx = 5 then
      @YulStmtValue.forLoop.elim (fun b => Decidable (YulStmtValue.forLoop a0 a1 a2 a3 = b)) b h
          fun b0 b1 b2 b3 =>
        let _ := list_located_yulStmtValue a0 b0;
        let _ := list_located_yulStmtValue a2 b2;
        let _ := list_located_yulStmtValue a3 b3;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)
            (Iff.of_eq (YulStmtValue.forLoop.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .switch a0 a1 a2 =>
    if h : b.ctorIdx = 6 then
      @YulStmtValue.switch.elim (fun b => Decidable (YulStmtValue.switch a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := nonemptyList_located_yulCaseValue a1 b1;
        let _ := option_list_located_yulStmtValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (YulStmtValue.switch.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .functionDef a0 a1 a2 a3 =>
    if h : b.ctorIdx = 7 then
      @YulStmtValue.functionDef.elim (fun b => Decidable (YulStmtValue.functionDef a0 a1 a2 a3 = b)) b h
          fun b0 b1 b2 b3 =>
        let _ := list_located_yulStmtValue a3 b3;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)
            (Iff.of_eq (YulStmtValue.functionDef.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .leave =>
    if h : b.ctorIdx = 8 then
      @YulStmtValue.leave.elim (fun b => Decidable (YulStmtValue.leave = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)
  | .break =>
    if h : b.ctorIdx = 9 then
      @YulStmtValue.break.elim (fun b => Decidable (YulStmtValue.break = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)
  | .continue =>
    if h : b.ctorIdx = 10 then
      @YulStmtValue.continue.elim (fun b => Decidable (YulStmtValue.continue = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 11 then
      @YulStmtValue.error.elim (fun b => Decidable (YulStmtValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def yulCaseValue : (a b : YulCaseValue) → Decidable (a = b)
  | .arm a0 a1, .arm b0 b1 =>
    let _ := list_located_yulStmtValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (YulCaseValue.arm.injEq ..).symm)

def list_located_yulStmtValue : (a b : List (Located YulStmtValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_yulStmtValue x y;
    let _ := list_located_yulStmtValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def nonemptyList_located_yulCaseValue :
    (a b : NonemptyList (Located YulCaseValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := located_yulCaseValue a0 b0;
    let _ := list_located_yulCaseValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyList.mk.injEq ..).symm)

def option_list_located_yulStmtValue :
    (a b : Option (List (Located YulStmtValue))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := list_located_yulStmtValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def located_yulStmtValue : (a b : Located YulStmtValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := yulStmtValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def located_yulCaseValue : (a b : Located YulCaseValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := yulCaseValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def list_located_yulCaseValue : (a b : List (Located YulCaseValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_yulCaseValue x y;
    let _ := list_located_yulCaseValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

end

instance : DecidableEq YulStmtValue := yulStmtValue
instance : DecidableEq YulCaseValue := yulCaseValue

mutual

def exprValue (a b : ExprValue) : Decidable (a = b) :=
  match a with
  | .literal a0 =>
    if h : b.ctorIdx = 0 then
      @ExprValue.literal.elim (fun b => Decidable (ExprValue.literal a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (ExprValue.literal.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .identifier a0 =>
    if h : b.ctorIdx = 1 then
      @ExprValue.identifier.elim (fun b => Decidable (ExprValue.identifier a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (ExprValue.identifier.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .dotConstructor a0 a1 a2 =>
    if h : b.ctorIdx = 2 then
      @ExprValue.dotConstructor.elim (fun b => Decidable (ExprValue.dotConstructor a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := option_delimitedList_located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (ExprValue.dotConstructor.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .proxy a0 a1 =>
    if h : b.ctorIdx = 3 then
      @ExprValue.proxy.elim (fun b => Decidable (ExprValue.proxy a0 a1 = b)) b h fun b0 b1 =>
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (ExprValue.proxy.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .lambda a0 a1 a2 a3 =>
    if h : b.ctorIdx = 4 then
      @ExprValue.lambda.elim (fun b => Decidable (ExprValue.lambda a0 a1 a2 a3 = b)) b h
          fun b0 b1 b2 b3 =>
        let _ := located_list_located_statementValue a3 b3;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)
            (Iff.of_eq (ExprValue.lambda.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .unary a0 a1 =>
    if h : b.ctorIdx = 5 then
      @ExprValue.unary.elim (fun b => Decidable (ExprValue.unary a0 a1 = b)) b h fun b0 b1 =>
        let _ := located_exprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (ExprValue.unary.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .binary a0 a1 a2 =>
    if h : b.ctorIdx = 6 then
      @ExprValue.binary.elim (fun b => Decidable (ExprValue.binary a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        let _ := located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (Iff.of_eq (ExprValue.binary.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .index a0 a1 a2 =>
    if h : b.ctorIdx = 7 then
      @ExprValue.index.elim (fun b => Decidable (ExprValue.index a0 a1 a2 = b)) b h fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        let _ := located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (Iff.of_eq (ExprValue.index.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .call a0 a1 =>
    if h : b.ctorIdx = 8 then
      @ExprValue.call.elim (fun b => Decidable (ExprValue.call a0 a1 = b)) b h fun b0 b1 =>
        let _ := located_exprValue a0 b0;
        let _ := delimitedList_located_exprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (ExprValue.call.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .field a0 a1 a2 =>
    if h : b.ctorIdx = 9 then
      @ExprValue.field.elim (fun b => Decidable (ExprValue.field a0 a1 a2 = b)) b h fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) (Iff.of_eq (ExprValue.field.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .conditional a0 a1 a2 a3 a4 =>
    if h : b.ctorIdx = 10 then
      @ExprValue.conditional.elim (fun b => Decidable (ExprValue.conditional a0 a1 a2 a3 a4 = b)) b h
          fun b0 b1 b2 b3 b4 =>
        let _ := located_exprValue a0 b0;
        let _ := located_exprValue a2 b2;
        let _ := located_exprValue a4 b4;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4)
            (Iff.of_eq (ExprValue.conditional.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .group a0 =>
    if h : b.ctorIdx = 11 then
      @ExprValue.group.elim (fun b => Decidable (ExprValue.group a0 = b)) b h fun b0 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (ExprValue.group.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .tuple a0 =>
    if h : b.ctorIdx = 12 then
      @ExprValue.tuple.elim (fun b => Decidable (ExprValue.tuple a0 = b)) b h fun b0 =>
        let _ := delimitedList_located_exprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (ExprValue.tuple.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .array a0 =>
    if h : b.ctorIdx = 13 then
      @ExprValue.array.elim (fun b => Decidable (ExprValue.array a0 = b)) b h fun b0 =>
        let _ := delimitedList_located_exprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (ExprValue.array.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .newArray a0 a1 a2 =>
    if h : b.ctorIdx = 14 then
      @ExprValue.newArray.elim (fun b => Decidable (ExprValue.newArray a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (ExprValue.newArray.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .slice a0 a1 a2 a3 a4 =>
    if h : b.ctorIdx = 15 then
      @ExprValue.slice.elim (fun b => Decidable (ExprValue.slice a0 a1 a2 a3 a4 = b)) b h
          fun b0 b1 b2 b3 b4 =>
        let _ := located_exprValue a0 b0;
        let _ := option_located_exprValue a2 b2;
        let _ := option_located_exprValue a4 b4;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4)
            (Iff.of_eq (ExprValue.slice.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 16 then
      @ExprValue.error.elim (fun b => Decidable (ExprValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def patternValue (a b : PatternValue) : Decidable (a = b) :=
  match a with
  | .wildcard a0 =>
    if h : b.ctorIdx = 0 then
      @PatternValue.wildcard.elim (fun b => Decidable (PatternValue.wildcard a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (PatternValue.wildcard.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .literal a0 =>
    if h : b.ctorIdx = 1 then
      @PatternValue.literal.elim (fun b => Decidable (PatternValue.literal a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (PatternValue.literal.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .binder a0 =>
    if h : b.ctorIdx = 2 then
      @PatternValue.binder.elim (fun b => Decidable (PatternValue.binder a0 = b)) b h fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (PatternValue.binder.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .constructor a0 a1 a2 a3 =>
    if h : b.ctorIdx = 3 then
      @PatternValue.constructor.elim (fun b => Decidable (PatternValue.constructor a0 a1 a2 a3 = b)) b h
          fun b0 b1 b2 b3 =>
        let _ := option_nonemptyDelimitedList_located_patternValue a3 b3;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3)
            (Iff.of_eq (PatternValue.constructor.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .comptime a0 a1 =>
    if h : b.ctorIdx = 4 then
      @PatternValue.comptime.elim (fun b => Decidable (PatternValue.comptime a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_exprValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (PatternValue.comptime.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .group a0 =>
    if h : b.ctorIdx = 5 then
      @PatternValue.group.elim (fun b => Decidable (PatternValue.group a0 = b)) b h fun b0 =>
        let _ := located_patternValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (PatternValue.group.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .tuple a0 =>
    if h : b.ctorIdx = 6 then
      @PatternValue.tuple.elim (fun b => Decidable (PatternValue.tuple a0 = b)) b h fun b0 =>
        let _ := delimitedList_located_patternValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (PatternValue.tuple.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 7 then
      @PatternValue.error.elim (fun b => Decidable (PatternValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def matchCaseValue : (a b : MatchCaseValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := located_patternValue a0 b0;
    let _ := located_list_located_statementValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (MatchCaseValue.mk.injEq ..).symm)

def matchArmsValue : (a b : MatchArmsValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_matchCaseValue a0 b0;
    let _ := option_located_list_located_statementValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (MatchArmsValue.mk.injEq ..).symm)

def forItemValue (a b : ForItemValue) : Decidable (a = b) :=
  match a with
  | .letDecl a0 a1 a2 =>
    if h : b.ctorIdx = 0 then
      @ForItemValue.letDecl.elim (fun b => Decidable (ForItemValue.letDecl a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := option_located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (ForItemValue.letDecl.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .expression a0 =>
    if h : b.ctorIdx = 1 then
      @ForItemValue.expression.elim (fun b => Decidable (ForItemValue.expression a0 = b)) b h
          fun b0 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (ForItemValue.expression.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assignValue a0 a1 a2 =>
    if h : b.ctorIdx = 2 then
      @ForItemValue.assignValue.elim (fun b => Decidable (ForItemValue.assignValue a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        let _ := located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (ForItemValue.assignValue.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assignBitNot a0 a1 =>
    if h : b.ctorIdx = 3 then
      @ForItemValue.assignBitNot.elim (fun b => Decidable (ForItemValue.assignBitNot a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (ForItemValue.assignBitNot.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)

def statementValue (a b : StatementValue) : Decidable (a = b) :=
  match a with
  | .letDecl a0 a1 a2 =>
    if h : b.ctorIdx = 0 then
      @StatementValue.letDecl.elim (fun b => Decidable (StatementValue.letDecl a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := option_located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (StatementValue.letDecl.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .returnStmt a0 =>
    if h : b.ctorIdx = 1 then
      @StatementValue.returnStmt.elim (fun b => Decidable (StatementValue.returnStmt a0 = b)) b h
          fun b0 =>
        let _ := option_located_exprValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (StatementValue.returnStmt.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .expression a0 a1 =>
    if h : b.ctorIdx = 2 then
      @StatementValue.expression.elim (fun b => Decidable (StatementValue.expression a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (StatementValue.expression.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assignValue a0 a1 a2 =>
    if h : b.ctorIdx = 3 then
      @StatementValue.assignValue.elim (fun b => Decidable (StatementValue.assignValue a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        let _ := located_exprValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (StatementValue.assignValue.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assignBitNot a0 a1 =>
    if h : b.ctorIdx = 4 then
      @StatementValue.assignBitNot.elim (fun b => Decidable (StatementValue.assignBitNot a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_exprValue a0 b0;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (StatementValue.assignBitNot.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .matchWith a0 a1 =>
    if h : b.ctorIdx = 5 then
      @StatementValue.matchWith.elim (fun b => Decidable (StatementValue.matchWith a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := nonemptyDelimitedList_located_exprValue a0 b0;
        let _ := located_matchArmsValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (StatementValue.matchWith.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .forLoop a0 a1 a2 a3 a4 =>
    if h : b.ctorIdx = 6 then
      @StatementValue.forLoop.elim (fun b => Decidable (StatementValue.forLoop a0 a1 a2 a3 a4 = b)) b h
          fun b0 b1 b2 b3 b4 =>
        let _ := list_located_forItemValue a1 b1;
        let _ := located_exprValue a2 b2;
        let _ := list_located_forItemValue a3 b3;
        let _ := located_list_located_statementValue a4 b4;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4)
            (Iff.of_eq (StatementValue.forLoop.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .whileLoop a0 a1 =>
    if h : b.ctorIdx = 7 then
      @StatementValue.whileLoop.elim (fun b => Decidable (StatementValue.whileLoop a0 a1 = b)) b h
          fun b0 b1 =>
        let _ := located_exprValue a0 b0;
        let _ := located_list_located_statementValue a1 b1;
        decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (StatementValue.whileLoop.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .ifThen a0 a1 a2 =>
    if h : b.ctorIdx = 8 then
      @StatementValue.ifThen.elim (fun b => Decidable (StatementValue.ifThen a0 a1 a2 = b)) b h
          fun b0 b1 b2 =>
        let _ := located_exprValue a0 b0;
        let _ := located_list_located_statementValue a1 b1;
        let _ := option_located_list_located_statementValue a2 b2;
        decidable_of_iff (a0 = b0 ∧ a1 = b1 ∧ a2 = b2)
            (Iff.of_eq (StatementValue.ifThen.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .block a0 =>
    if h : b.ctorIdx = 9 then
      @StatementValue.block.elim (fun b => Decidable (StatementValue.block a0 = b)) b h fun b0 =>
        let _ := list_located_statementValue a0 b0;
        decidable_of_iff (a0 = b0) (Iff.of_eq (StatementValue.block.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .assembly a0 =>
    if h : b.ctorIdx = 10 then
      @StatementValue.assembly.elim (fun b => Decidable (StatementValue.assembly a0 = b)) b h
          fun b0 =>
        decidable_of_iff (a0 = b0) (Iff.of_eq (StatementValue.assembly.injEq ..).symm)
    else isFalse fun e => h (by subst e; rfl)
  | .breakStmt =>
    if h : b.ctorIdx = 11 then
      @StatementValue.breakStmt.elim (fun b => Decidable (StatementValue.breakStmt = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)
  | .continueStmt =>
    if h : b.ctorIdx = 12 then
      @StatementValue.continueStmt.elim (fun b => Decidable (StatementValue.continueStmt = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)
  | .error =>
    if h : b.ctorIdx = 13 then
      @StatementValue.error.elim (fun b => Decidable (StatementValue.error = b)) b h (isTrue rfl)
    else isFalse fun e => h (by subst e; rfl)

def option_delimitedList_located_exprValue :
    (a b : Option (DelimitedList (Located ExprValue))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := delimitedList_located_exprValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def located_list_located_statementValue :
    (a b : Located (List (Located StatementValue))) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_statementValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def located_exprValue : (a b : Located ExprValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := exprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def delimitedList_located_exprValue : (a b : DelimitedList (Located ExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_exprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (DelimitedList.mk.injEq ..).symm)

def option_located_exprValue : (a b : Option (Located ExprValue)) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := located_exprValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def option_nonemptyDelimitedList_located_patternValue :
    (a b : Option (NonemptyDelimitedList (Located PatternValue))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := nonemptyDelimitedList_located_patternValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def located_patternValue : (a b : Located PatternValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := patternValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def delimitedList_located_patternValue :
    (a b : DelimitedList (Located PatternValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := list_located_patternValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (DelimitedList.mk.injEq ..).symm)

def list_located_matchCaseValue : (a b : List (Located MatchCaseValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_matchCaseValue x y;
    let _ := list_located_matchCaseValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def option_located_list_located_statementValue :
    (a b : Option (Located (List (Located StatementValue)))) → Decidable (a = b)
  | none, none => isTrue rfl
  | some x, some y =>
    let _ := located_list_located_statementValue x y;
    decidable_of_iff (x = y) (Iff.of_eq (Option.some.injEq ..).symm)
  | none, some _ | some _, none => isFalse nofun

def nonemptyDelimitedList_located_exprValue :
    (a b : NonemptyDelimitedList (Located ExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := nonemptyList_located_exprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyDelimitedList.mk.injEq ..).symm)

def located_matchArmsValue : (a b : Located MatchArmsValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := matchArmsValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def list_located_forItemValue : (a b : List (Located ForItemValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_forItemValue x y;
    let _ := list_located_forItemValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def list_located_statementValue : (a b : List (Located StatementValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_statementValue x y;
    let _ := list_located_statementValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def list_located_exprValue : (a b : List (Located ExprValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_exprValue x y;
    let _ := list_located_exprValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def nonemptyDelimitedList_located_patternValue :
    (a b : NonemptyDelimitedList (Located PatternValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := nonemptyList_located_patternValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyDelimitedList.mk.injEq ..).symm)

def list_located_patternValue : (a b : List (Located PatternValue)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    let _ := located_patternValue x y;
    let _ := list_located_patternValue xs ys;
    decidable_of_iff (x = y ∧ xs = ys) (Iff.of_eq (List.cons.injEq ..).symm)
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def located_matchCaseValue : (a b : Located MatchCaseValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := matchCaseValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def nonemptyList_located_exprValue : (a b : NonemptyList (Located ExprValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := located_exprValue a0 b0;
    let _ := list_located_exprValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyList.mk.injEq ..).symm)

def located_forItemValue : (a b : Located ForItemValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := forItemValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def located_statementValue : (a b : Located StatementValue) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := statementValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (Located.mk.injEq ..).symm)

def nonemptyList_located_patternValue :
    (a b : NonemptyList (Located PatternValue)) → Decidable (a = b)
  | ⟨a0, a1⟩, ⟨b0, b1⟩ =>
    let _ := located_patternValue a0 b0;
    let _ := list_located_patternValue a1 b1;
    decidable_of_iff (a0 = b0 ∧ a1 = b1) (Iff.of_eq (NonemptyList.mk.injEq ..).symm)

end

instance : DecidableEq ExprValue := exprValue
instance : DecidableEq PatternValue := patternValue
instance : DecidableEq MatchCaseValue := matchCaseValue
instance : DecidableEq MatchArmsValue := matchArmsValue
instance : DecidableEq ForItemValue := forItemValue
instance : DecidableEq StatementValue := statementValue

deriving instance DecidableEq for TypeAliasDeclValue, EnumConstructorValue, EnumDeclValue,
  ReturnClause, FunctionSignature, FunctionDeclValue, TraitMethodValue, TraitDeclValue,
  ImplMethodValue, ImplDeclValue, ContractFieldValue, ConstructorDeclValue, FallbackDeclValue,
  ContractMemberValue, ContractMember, ContractDeclValue

end Solcore.Syntax.DecideEquality

namespace Solcore.Frontend

deriving instance DecidableEq for ProgramFunctionSignature, ProgramTraitMethodSignature,
  ProgramImplMethodSignature, ProgramTraitSignature, ProgramImplementationSignature,
  ProgramDataConstructorSignature, ProgramDataSignature, ProgramContractSignature,
  ProgramSignatures

end Solcore.Frontend
