import Solcore.Prove.Tactic
import Solcore.Prove.Load.Command

namespace Solcore.Prove.Project.Entry
open Lean Meta Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval

def field (label : Ident) (suffix : Name) : Ident := mkIdentFrom label (label.getId ++ suffix)

def data (label : Ident) (value : Expr) : CommandElabM Unit := liftTermElabM do
  let name := (← getCurrNamespace) ++ label.getId
  Load.addData name (← inferType value) value
  setReducibleAttribute name

private def elems (e : Expr) : MetaM (Array Expr) := do
  let some xs ← getListLit? e | throwError "expected a list in a prepared dispatch body"
  return xs

private def rhsOf (name : Name) (read : Expr → MetaM α) : MetaM α := do
  forallTelescope (← getConstInfo name).type fun _ eq => do
    let some (_, _, rhs) := eq.eq? | throwError "expected a checked equation at {name}"
    let_expr Option.some _ result := rhs | throwError "expected a selected value at {name}"
    read result

/-- A prepared method's selected definition, specialization and full callee dictionary. -/
structure Selected where
  owner : Name
  types : Array Expr
  dict : Expr

private def typesOf (subst : Expr) : MetaM (Array Expr) := do
  (← elems subst).mapM fun e => do
    let_expr Prod.mk _ _ _ ty := e | throwError "expected a parameter substitution"
    return ty

def selected (parent : Ident) (method : String) : CommandElabM Selected := liftTermElabM do
  let name := (← getCurrNamespace) ++ parent.getId
  let some info := (Tactic.prepared.getState (← getEnv)).find? name | throwError "unprepared body {parent}"
  let mut choices := #[]
  for rule in info.rules do
    let .apply lemma #[selection] := rule | continue
    if lemma == ``evalForm_methodCall then
      let result ← rhsOf selection fun pair => do
        let_expr Prod.mk _ _ body dict := pair | throwError "expected a method and its evidence"
        let some fn := (← getConstInfo body.getAppFn.constName!).value? | throwError "missing body"
        lambdaTelescope fn fun _ value => do
          let_expr methodBodyInstance _ entry subst := value | throwError "expected a specialized method"
          let_expr MethodEntry.mk _ _ _ defn := entry | throwError "expected a method entry"
          return (⟨defn.constName!.getPrefix, ← typesOf subst, dict⟩ : Selected)
      if result.owner.getString! == method then choices := choices.push result
  let #[one] := choices | throwError "expected one selected {method} in {parent}, found {choices.size}"
  return one

/-- Recover the instantiation and dictionary actually used at a prepared direct call site. -/
def directCall (parent : Ident) (callee : Name) : CommandElabM (Ident × Selected) := liftTermElabM do
  let name := (← getCurrNamespace) ++ parent.getId
  let some info := (Tactic.prepared.getState (← getEnv)).find? name | throwError "unprepared body {parent}"
  for rule in info.rules do
    let .apply lemma #[_, _, _, produced] := rule | continue
    if lemma == ``evalForm_directApply then
      let suffix := (produced.getString!.drop "produces".length).toString
      let instName := name.str ("instantiation" ++ suffix)
      let some inst := (← getConstInfo instName).value? | throwError "missing call"
      let_expr DeclarationInstantiation.mk id subst _ _ _ _ := inst | throwError "expected a direct call"
      if id.constName? == some (callee ++ `id) then
        return (mkCIdent instName, ⟨callee, ← typesOf subst, ← rhsOf produced pure⟩)
  throwError "no call to {callee} in {parent}"

def direct (parent : Ident) (callee : Name) : CommandElabM Selected :=
  return (← directCall parent callee).2

def prepare (label base : Ident) (s : Selected) : CommandElabM Unit := do
  let ts := field label `types
  let ds := field label `dictionary
  data ts (Load.listExpr (mkConst ``TypeSystem.Ty) s.types)
  data ds s.dict
  let owner := mkCIdent (s.owner ++ `definition)
  elabCommand (← `(solcore_prepare $owner as $label in $base at $ts with $ds))

private def index (id : Expr) : MetaM Nat := do
  let some i ← getNatValue? id.appArg!.appArg! | throwError "invalid expression index"
  return i

/-- Reconstruct the constructor argument at the actual call of `exec` of the trait `entry`
(std's `RunContract`). The emitted forwarding theorem checks this value against evaluation
of the typed entry. -/
def rootArgument (entry runtime : Name) (prepared : Ident) : CommandElabM Expr := liftTermElabM do
  let nodes ← Load.nodeTerms (runtime ++ `source)
  let ns := (← getCurrNamespace) ++ prepared.getId
  let mut vals : Std.HashMap Nat Expr := {}
  for i in (List.range nodes.size).reverse do
    let_expr Node.expression e := nodes[i]! | continue
    let form := e.getAppArgs[3]!
    let children := fun args => do (← elems args).mapM fun id => do
      let some v := vals[← index id]? | throwError "unexpected expression in entry descriptor"
      return v
    let v ← match_expr form with
      | ExpressionForm.constructor inst args =>
        pure (mkApp2 (mkConst ``Value.constructed) inst (Load.listExpr (mkConst ``Value) (← children args)))
      | ExpressionForm.tuple args => Tactic.loadedTerm (mkApp (mkConst ``packValues)
          (Load.listExpr (mkConst ``Value) (← children args)))
      | ExpressionForm.reference _ res => do
        let_expr ReferenceResolution.declaration inst := res | continue
        let dict ← rhsOf (ns.str ("produces" ++ toString i)) pure
        pure (mkApp (mkConst ``Value.global) (mkApp2 (mkConst ``GlobalFunction.mk) inst dict))
      | ExpressionForm.methodCall trait name _ args => do
        unless trait.isConstOf entry && getStringValue? name == some "exec" do
          throwError "expected RunContract.exec at the runtime entry"
        let #[v] ← children args | throwError "expected a single contract descriptor"
        return v
      | _ => continue
    vals := vals.insert i v
  throwError "runtime entry has no RunContract.exec call"

def payload (v : Expr) (expected : Name) : MetaM (Array Expr) := do
  let_expr Value.constructed inst args := v | throwError "expected a {expected.getPrefix} descriptor"
  let_expr DataConstructorInstantiation.mk ctor _ _ _ := inst | throwError "invalid constructor"
  let_expr ProgramDataConstructorId.mk id _ := ctor | throwError "invalid constructor identity"
  unless id.isConstOf expected do throwError "expected {expected}, found {id}"
  elems args

def loadContract (contract : Ident) : CommandElabM (Name × Load.ContractInfo × Load.Loaded) := liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo contract
  for lib in Load.libraries.getState (← getEnv) do
    for c in lib.library.contracts do
      if (Load.leanName lib.namespaceName c.name ++ `contract) == name then return (name, c, lib)
  throwErrorAt contract "expected a loaded contract"

end Solcore.Prove.Project.Entry

