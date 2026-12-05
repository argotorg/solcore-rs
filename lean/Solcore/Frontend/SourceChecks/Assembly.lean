import Solcore.Frontend.SourceChecks.Body

/-! Check each inline Yul result at its use site and retain source-variable accesses for flow analysis. -/
namespace Solcore.Frontend.SourceChecks.Assembly
open Syntax

private abbrev Functions := List (String × Nat)

private structure Checked where
  action : Action := .seq []
  errors : List Diagnostic := []

private def seq (xs : List Checked) : Checked :=
  ⟨.seq (xs.map (·.action)), xs.flatMap (·.errors)⟩

private structure Value extends Checked where
  count : Option Nat := none
  halts : Bool := false

private inductive Use where
  | targets (n : Nat) (stmt : SourceSpan)
  | operand | condition | discard

private def valueError (use : Use) (span : SourceSpan) (n : Nat) (halts : Bool) : List Diagnostic :=
  match use with
  | .targets expected stmt =>
    if n == expected then [] else if expected == 1 && halts then
      [⟨"SC0445", span, "halting operation gives no value", none⟩]
    else [⟨"SC0203", stmt, s!"expected {expected} values, got {n}", none⟩]
  | .operand =>
    if n == 1 then [] else
      [⟨if halts then "SC0449" else "SC0201", span, s!"operand requires one value, got {n}", none⟩]
  | .condition =>
    if n == 1 then [] else
      [⟨if n == 0 then "SC0449" else "SC0447", span, s!"condition requires one value, got {n}", none⟩]
  | .discard =>
    if n == 0 then [] else [⟨"SC0446", span, "Yul expression statement gives a value", none⟩]

private def value (fs : Functions) (use : Use) (span : SourceSpan) (v : YulExprValue) : Value := Id.run do
  let result : Value := match v with
    | .literal _ => {count := some 1}
    | .identifier n => {count := some 1, action := .read n}
    | .error => {}
    | .call n args => Id.run do
      let args := seq (args.elements.map fun e => (value fs .operand e.span e.value).toChecked)
      if let some (_, count) := fs.find? (·.1 == n.value) then
        return {args with count := some count}
      let some op := Evm.Opcode.ofName? n.value | return {args with}
      let halts := match op with
        | .stop | .«return» | .revert | .invalid | .selfdestruct => true
        | _ => false
      return {args with count := some (if op.returnsWord then 1 else 0), halts}
  return {result with errors := result.errors ++ result.count.toList.flatMap (fun n => valueError use span n result.halts)}
termination_by sizeOf v
decreasing_by
  simp_wf
  have := memberSize (by assumption)
  simp only [locatedSize, delimitedSize] at *
  omega

private def heads (ss : List YulStmt) : Functions × List Diagnostic := Id.run do
  let mut names : Functions := []
  let mut errors := []
  for s in ss do
    if let .functionDef name _ rets _ := s.value then
      if names.any (·.1 == name.value) then
        errors := ⟨"SC0432", name.span, s!"duplicate Yul function '{name.value}'", none⟩ :: errors
      names := (name.value, (rets.map (·.value.names.toList.length)).getD 0) :: names
  return (names, errors.reverse)

private inductive Region where
  | outside | initializer | post | body

private def controlError (span : SourceSpan) (name : String) (region : Region) : List Diagnostic :=
  match region with
  | .body => []
  | .outside => [⟨"SC0251", span, s!"Yul '{name}' outside a loop body", none⟩]
  | .initializer => [⟨"SC0251", span, s!"Yul '{name}' in a for-loop initializer", none⟩]
  | .post => [⟨"SC0251", span, s!"Yul '{name}' in a for-loop post", none⟩]

local macro "yul_decreasing" : tactic => `(tactic|
  all_goals
    simp_wf
    all_goals try (have := memberSize (by assumption))
    all_goals simp only [locatedSize, nonemptySize, Option.some.sizeOf_spec] at *
    all_goals omega)

mutual
  private def block (fs : Functions) (region : Region) (ss : List YulStmt) : Checked :=
    let (localHeads, errors) := heads ss
    let inner := localHeads ++ fs
    let b := seq (ss.map fun s => stmt inner region s.span s.value)
    {b with errors := errors ++ b.errors}
  termination_by sizeOf ss
  decreasing_by yul_decreasing

  private def arm (fs : Functions) (region : Region) (v : YulCaseValue) : Checked :=
    match v with
    | .arm _ ss => block fs region ss
  termination_by sizeOf v
  decreasing_by yul_decreasing

  private def stmt (fs : Functions) (region : Region) (span : SourceSpan) (v : YulStmtValue) : Checked :=
    match v with
    | .block ss =>
      let b := block fs region ss
      {b with action := .block b.action}
    | .letDecl names init =>
      let rhs := init.map fun e => (value fs (.targets names.toList.length span) e.span e.value).toChecked
      {action := .seq ((rhs.map (·.action)).toList ++ names.toList.map fun n => .declare span n none true),
       errors := rhs.toList.flatMap (·.errors)}
    | .assign names e =>
      let r := value fs (.targets names.toList.length span) e.span e.value
      ⟨.seq (r.action :: names.toList.map Action.write), r.errors⟩
    | .expression e =>
      let r := value fs .discard e.span e.value
      ⟨if r.halts then .seq [r.action, .exitPath] else r.action, r.errors⟩
    | .ifThen c ss =>
      let r := value fs .condition c.span c.value
      let b := block fs region ss
      ⟨.seq [r.action, .choice [b.action, .seq []]], r.errors ++ b.errors⟩
    | .switch e cases defaultBody =>
      let r := value fs .condition e.span e.value
      let branches := arm fs region cases.head.value :: cases.tail.map (fun c => arm fs region c.value)
      let other : Checked := match defaultBody with | none => {} | some ss => block fs region ss
      ⟨.seq [r.action, .choice ((branches ++ [other]).map (·.action))],
       r.errors ++ branches.flatMap (·.errors) ++ other.errors⟩
    | .forLoop i c p b =>
      let init := block fs .initializer i
      let inner := (heads i).1 ++ fs
      let cond := value inner .condition c.span c.value
      let post := block inner .post p
      let body := block inner .body b
      ⟨.loop init.action cond.action body.action post.action,
        init.errors ++ cond.errors ++ post.errors ++ body.errors⟩
    | .functionDef _ _ _ ss => {errors := (block fs .outside ss).errors}
    | .leave => {action := .exitPath}
    | .break => ⟨.exitPath, controlError span "break" region⟩
    | .continue => ⟨.continuePath, controlError span "continue" region⟩
    | .error => {}
  termination_by sizeOf v
  decreasing_by yul_decreasing
end

def check (body : List YulStmt) (inSourceLoop : Bool := false) : List Diagnostic :=
  (block [] (if inSourceLoop then .body else .outside) body).errors

/-- A function definition contributes no source reads or writes. Yul bindings end at this block. -/
def accesses (body : List YulStmt) : Action := .block (block [] .outside body).action

end Solcore.Frontend.SourceChecks.Assembly
