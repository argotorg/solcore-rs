import Solcore.Evm.Yul.Environment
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
      [⟨"SC0445", span, "halting operation gives no value", none, []⟩]
    else [⟨"SC0203", stmt, s!"expected {expected} values, got {n}", none, []⟩]
  | .operand =>
    if n == 1 then [] else
      [⟨if halts then "SC0449" else "SC0201", span, s!"operand requires one value, got {n}", none, []⟩]
  | .condition =>
    if n == 1 then [] else
      [⟨if n == 0 then "SC0449" else "SC0447", span, s!"condition requires one value, got {n}", none, []⟩]
  | .discard =>
    if n == 0 then [] else [⟨"SC0446", span, "Yul expression statement gives a value", none, []⟩]

private def literalWord (l : YulLiteral) : Option Core.Word × List Diagnostic :=
  match SourceInference.NativeAssembly.literal l with
  | .ok v => match v.toWord with
    | .ok w => (some w, [])
    | .error (.longString bytes) =>
      (none, [⟨"SC0256", l.span, s!"Yul string literal exceeds 32 bytes (found {bytes})", none, []⟩])
    | .error _ => (none, [])
  | .error _ => match l.value with
    | .decimal _ | .hexadecimal _ =>
      (none, [⟨"SC0255", l.span, "Yul integer exceeds 256 bits", none, []⟩])
    | _ => (none, [])

private def caseWords (cs : List YulCase) : List Diagnostic := Id.run do
  let mut seen : List (Core.Word × SourceSpan) := []
  let mut errors := []
  for c in cs do
    let .arm lit _ := c.value
    let (w, ds) := literalWord lit
    errors := errors ++ ds
    if let some w := w then
      if let some first := seen.lookup w then
        errors := errors ++ [⟨"SC0252", lit.span, "duplicate Yul switch case value", first, []⟩]
      else seen := (w, lit.span) :: seen
  return errors

/-- `cs` cut at its first `i_`. -/
private def cutAtI : List Char → Option (List Char × List Char)
  | 'i' :: '_' :: rest => some ([], rest)
  | c :: rest => (cutAtI rest).map fun (before, after) => (c :: before, after)
  | [] => none

/-- A count of `verbatim_<n>i_<m>o`: `0`, or one or two digits without a leading zero. -/
private def verbatimCount (cs : List Char) : Bool :=
  cs == ['0'] ||
    ((cs.length == 1 || cs.length == 2) && cs.head? != some '0' && cs.all Char.isDigit)

/-- Whether `name` is `verbatim_<n>i_<m>o`, as upstream reads a `verbatim` builtin's name. -/
private def verbatimName (name : String) : Bool :=
  let rest := name.toList.drop 9
  "verbatim_".toList.isPrefixOf name.toList && rest.getLast? == some 'o' &&
    match cutAtI rest.dropLast with
    | some (inputs, outputs) => verbatimCount inputs && verbatimCount outputs
    | none => false

/-- The operand of a builtin that names an object, an immutable, a library or verbatim bytecode.
A string literal there is a name, not a word, so the word checks leave it alone and it may exceed
32 bytes, as upstream's `unbounded_string_operand`. -/
private def nameOperand (name : String) (index : Nat) : Bool :=
  match name with
  | "dataoffset" | "datasize" | "loadimmutable" | "linkersymbol" => index == 0
  | "setimmutable" => index == 1
  | _ => index == 0 && verbatimName name

private def stringLiteral (e : YulExpr) : Bool :=
  match e.value with
  | .literal ⟨_, .string _⟩ => true
  | _ => false

private def guardArgument (name : String) (args : List YulExpr) : List Diagnostic :=
  match name, args with
  | "memoryguard", arg :: _ => match arg.value with
    | .literal ⟨_, .decimal _⟩ | .literal ⟨_, .hexadecimal _⟩ => []
    | _ => [⟨"SC0254", arg.span, "Yul memoryguard requires a numeric literal argument", none, []⟩]
  | _, _ => []

private def value (fs : Functions) (use : Use) (span : SourceSpan) (v : YulExprValue) : Value := Id.run do
  let result : Value := match v with
    | .literal l => {count := some 1, errors := (literalWord l).2}
    | .identifier n => {count := some 1, action := .read n}
    | .error => {}
    | .call n args => Id.run do
      -- A string literal at a builtin's name operand is a name, which no word check reads; a
      -- function of the block that shares the builtin's name takes words there.
      let builtin := (fs.find? (·.1 == n.value)).isNone
      let checked := seq (args.elements.attach.zipIdx.map fun (⟨e, _member⟩, index) =>
        if builtin && nameOperand n.value index && stringLiteral e then {}
        else (value fs .operand e.span e.value).toChecked)
      if let some (_, count) := fs.find? (·.1 == n.value) then
        return {checked with count := some count}
      let some op := Evm.Opcode.ofName? n.value | return {checked with}
      let halts := match op with
        | .stop | .«return» | .revert | .invalid | .selfdestruct => true
        | _ => false
      return {checked with
        count := some (if op.returnsWord then 1 else 0)
        halts
        errors := checked.errors ++ guardArgument n.value args.elements}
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
        errors := ⟨"SC0432", name.span, s!"duplicate Yul function '{name.value}'", none, []⟩ :: errors
      names := (name.value, (rets.map (·.value.names.toList.length)).getD 0) :: names
  return (names, errors.reverse)

private inductive Region where
  | outside | initializer | post | body

private structure Control where
  region : Region := .outside
  inFunction : Bool := false
  inSourceLoop : Bool := false

private def controlError (span : SourceSpan) (name : String) (c : Control) : List Diagnostic :=
  match c.region with
  | .body => []
  | _ =>
    let note := if c.inSourceLoop then "; an assembly block cannot break or continue a source loop" else ""
    [⟨"SC0251", span, s!"Yul '{name}' requires a Yul for-loop body in this assembly block{note}", none, []⟩]

local macro "yul_decreasing" : tactic => `(tactic|
  all_goals
    simp_wf
    all_goals try (have := memberSize (by assumption))
    all_goals simp only [locatedSize, nonemptySize, Option.some.sizeOf_spec] at *
    all_goals omega)

mutual
  private def block (fs : Functions) (region : Control) (ss : List YulStmt) : Checked :=
    let (localHeads, errors) := heads ss
    let inner := localHeads ++ fs
    let b := seq (ss.map fun s => stmt inner region s.span s.value)
    {b with errors := errors ++ b.errors}
  termination_by sizeOf ss
  decreasing_by yul_decreasing

  private def arm (fs : Functions) (region : Control) (v : YulCaseValue) : Checked :=
    match v with
    | .arm _ ss => block fs region ss
  termination_by sizeOf v
  decreasing_by yul_decreasing

  private def stmt (fs : Functions) (region : Control) (span : SourceSpan) (v : YulStmtValue) : Checked :=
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
       r.errors ++ caseWords cases.toList ++ branches.flatMap (·.errors) ++ other.errors⟩
    | .forLoop i c p b =>
      let init := block fs {region with region := .initializer} i
      let inner := (heads i).1 ++ fs
      let cond := value inner .condition c.span c.value
      let post := block inner {region with region := .post} p
      let body := block inner {region with region := .body} b
      ⟨.loop init.action cond.action body.action post.action,
        init.errors ++ cond.errors ++ post.errors ++ body.errors⟩
    | .functionDef n _ _ ss =>
      let errors := match region.region with
        | .initializer => [⟨"SC0253", n.span, "cannot define a Yul function in a for-loop initializer", none, []⟩]
        | _ => []
      {errors := errors ++ (block fs {inFunction := true, inSourceLoop := region.inSourceLoop} ss).errors}
    | .leave =>
      {errors := if region.inFunction then [] else
        [⟨"SC0251", span, "Yul 'leave' requires a Yul function defined in this assembly block", none, []⟩]}
    | .break => ⟨.exitPath, controlError span "break" region⟩
    | .continue => ⟨.continuePath, controlError span "continue" region⟩
    | .error => {}
  termination_by sizeOf v
  decreasing_by yul_decreasing
end

def check (body : List YulStmt) (inSourceLoop : Bool := false) : List Diagnostic :=
  (block [] {inSourceLoop} body).errors

/-- A function definition contributes no source reads or writes. Yul bindings end at this block. -/
def accesses (body : List YulStmt) : Action := .block (block [] {} body).action

end Solcore.Frontend.SourceChecks.Assembly
