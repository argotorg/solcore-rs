import Solcore.Prove.Eval.Statement
import Solcore.Frontend.SourceInference.Expression

/-! Definite initialization at local reads. Branches join by union of possibly empty cells.
A loop may do zero rounds. A completed straight-line Yul assignment initializes its
source destinations. A more complex block gets no credit for conditional writes. -/

namespace Solcore.Prove.Eval.Survey

open Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics.Dynamic
open Solcore.Evm.Yul

inductive Finding where
  | refused (reason : String)
  | failed (check : String)
  | conditional (reason : String)
  | dictionary
  | incomplete (why : String)
  deriving BEq, Repr

private abbrev EmptyLocals := List Resolved.LocalId
private abbrev Scan := StateM (List Finding)

private def note (f : Finding) : Scan Unit := modify (fun fs => f :: fs)

private def readExpr (s : TypedSource) (empty : EmptyLocals) : Nat → ExpressionId → Scan Unit
  | 0, _ => note (.incomplete "expression graph exceeded its node count")
  | fuel + 1, id => do
    let some n := s.lookupExpression? id | note (.failed "expression occurrence")
    match n.form with
    | .reference _ (.local b) =>
        if empty.contains b then note (.conditional "local without a value")
    | _ =>
        for child in n.form.references do
          if let .expression e := child then readExpr s empty fuel e

private def afterLet (b : TypedBinder) (init : Option ExpressionId) (empty : EmptyLocals) :
    EmptyLocals :=
  match init, b.scheme.body with
  | none, .mapping .. => empty
  | none, _ => b.id :: empty
  | some _, _ => empty

private def afterAssign (a : AssignmentResolution) (empty : EmptyLocals) : EmptyLocals :=
  if a.target.projections.isEmpty then empty.erase a.target.root else empty

private def item (s : TypedSource) (fuel : Nat) (empty : EmptyLocals) (i : ForItemForm) :
    Scan EmptyLocals := do
  for child in i.references do
    if let .expression e := child then readExpr s empty fuel e
  return match i with
    | .letDecl b init => afterLet b init empty
    | .assignValue a .. => afterAssign a empty
    | _ => empty

/-- Inspect opcode arities and literal/operand availability throughout a block, including
untaken branches. A labelled builtin reads the object view of the frame that runs it, so it
refuses only in a frame without one; given words in place of its label, it always refuses. -/
private def yulError (why : Reason) : Finding := .failed s!"Yul: {repr why}"

private def frameView (op : Evm.Opcode) : Finding :=
  .conditional s!"Yul: {repr op} reads the frame's object view"

mutual
  private def yulExpr (unavailable : Nat → Bool) : Expr → List Finding
    | .lit l => match l.toWord with
      | .error e => [yulError e]
      | .ok _ => []
    | .var (.source i) =>
        if unavailable i then [.conditional s!"Yul: {repr (Reason.unknownVar (.source i))}"] else []
    | .var (.yul _) => []
    | .call c args =>
        let (n, nested) := yulArgs unavailable args
        match c with
        | .function _ => nested
        | .opcode op =>
            if n != op.arity then yulError (.opcode op (.wrongArity op.arity n)) :: nested
            else match op.labelIndex?, args with
              | none, _ => nested
              | some _, .cons (.lit (.string _)) .nil => [frameView op]
              | some _, .cons base (.cons (.lit (.string _)) (.cons value .nil)) =>
                frameView op :: (yulExpr unavailable base ++ yulExpr unavailable value)
              | some _, _ => yulError (.opcode op .objectLayoutUnavailable) :: nested

  private def yulArgs (unavailable : Nat → Bool) : Args → Nat × List Finding
    | .nil => (0, [])
    | .cons e rest =>
        let (n, sites) := yulArgs unavailable rest
        (n + 1, yulExpr unavailable e ++ sites)
end

mutual
  private def yulBlock (unavailable : Nat → Bool) : Block → List Finding
    | .nil => []
    | .cons head tail =>
        let writes := match head with
          | .assign vs _ | .let_ vs _ => vs
          | _ => []
        yulStmt unavailable head ++
          yulBlock (fun i => unavailable i && !writes.contains (.source i)) tail

  private def yulStmt (u : Nat → Bool) : Stmt → List Finding
    | .let_ _ e => e.toList.flatMap (yulExpr u)
    | .assign _ e | .expr e => yulExpr u e
    | .block b | .function _ _ _ b => yulBlock u b
    | .if_ c b => yulExpr u c ++ yulBlock u b
    | .switch e cs => yulExpr u e ++ yulCases u cs
    | .for_ i c p b => yulBlock u i ++ yulExpr u c ++ yulBlock u p ++ yulBlock u b
    | .leave | .break_ | .continue_ => []

  private def yulCases (u : Nat → Bool) : Cases → List Finding
    | .nil => []
    | .default_ b => yulBlock u b
    | .cons _ b tail => yulBlock u b ++ yulCases u tail
end

/-- Only the prefix before a possible transfer of control contributes definite writes. -/
private def yulWrites : Block → List Var
  | .nil => []
  | .cons (.assign names _) tail | .cons (.let_ names _) tail => names ++ yulWrites tail
  | .cons (.expr _) tail | .cons (.function ..) tail => yulWrites tail
  | _ => []

/-- Coverage needed at an initialization join. More deeply nested patterns may leave a
spurious fallthrough, which keeps the read in the survey. -/
private def exhausts (sigs : ProgramSignatures) (ty : Solcore.TypeSystem.Ty)
    (arms : List TypedMatchCase) : Bool := Id.run do
  if arms.any (Detail.typedPatternIsCatchall ·.pattern) then return true
  if ty == .bool then
    let rows := arms.map (·.pattern.coverageRow)
    return Detail.coverageHeadsBool true rows && Detail.coverageHeadsBool false rows
  let some (id, _) := Detail.nominalTypeParts? ty | return false
  let some dataType := sigs.dataType? id | return false
  return dataType.constructors.all fun ctor => arms.any fun arm =>
    match arm.pattern.resolution with
    | .constructor inst children =>
        inst.constructor == ctor.id && Detail.constructorArgumentsIrrefutable inst children
    | _ => false

private def steps (sigs : ProgramSignatures) (s : TypedSource) :
    Nat → Bool → EmptyLocals → StatementId → Scan EmptyLocals
  | 0, _, empty, _ => do
      note (.incomplete "statement graph exceeded its node count")
      return empty
  | fuel + 1, inLoop, empty, id => do
      let some node := s.lookupStatement? id | do
        note (.failed "statement occurrence")
        return empty
      let read := readExpr s empty (s.nodes.length + 1)
      let branch := fun body => body.foldlM (steps sigs s fuel inLoop) empty
      match node.form with
      | .letDecl b init =>
          init.forM read
          return afterLet b init empty
      | .assignValue a _ rhs =>
          read rhs
          for id in a.references do
            if let .expression e := id then read e
          return afterAssign a empty
      | .assignBitNot a =>
          for id in a.references do
            if let .expression e := id then read e
          return empty
      | .returnStmt val =>
          val.forM read
          return empty
      | .expression e _ =>
          read e
          return empty
      | .block body => branch body
      | .ifThen cond yes no =>
          read cond
          return ((← branch yes) ++ (← branch (no.getD []))).eraseDups
      | .matchWith r =>
          read r.scrutinee
          let arms ← r.cases.mapM fun arm => branch arm.body
          let other ← match r.defaultBody with
            | some body => branch body
            | none => pure (if (s.lookupExpression? r.scrutinee).any (exhausts sigs ·.type r.cases)
                            then [] else empty)
          return (arms.flatten ++ other).eraseDups
      | .forLoop ini cond post body =>
          let entered ← ini.foldlM (item s (s.nodes.length + 1)) empty
          readExpr s entered (s.nodes.length + 1) cond
          let round ← body.foldlM (steps sigs s fuel true) entered
          -- A continue can reach the post before assignments later in the body.
          let _ ← post.foldlM (item s (s.nodes.length + 1)) (entered ++ round).eraseDups
          return entered
      | .whileLoop cond body =>
          read cond
          let _ ← body.foldlM (steps sigs s fuel true) empty
          return empty
      | .breakStmt | .continueStmt =>
          unless inLoop do note (.refused "control leaving a body")
          return empty
      | .assembly locals block =>
          let unavailable := fun i => (locals[i]?.map empty.contains).getD true
          for finding in yulBlock unavailable block do note finding
          let writes := (yulWrites block).filterMap fun
            | .source i => locals[i]?
            | .yul _ => none
          return empty.filter (!writes.contains ·)

def flowChecks (sigs : ProgramSignatures) (s : TypedSource) : List Finding := Id.run do
  let some roots := statementRoots? s.roots | return [.refused "expression root"]
  let (_, found) := (roots.foldlM (steps sigs s (s.nodes.length + 1) false) []).run []
  return found.eraseDups

end Solcore.Prove.Eval.Survey
