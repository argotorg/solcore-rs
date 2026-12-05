import Solcore.Prove.Load.Admission.Certificate
import Solcore.Prove.Load.Admission.Source

/-! Checking fault admission at load time and explaining a refused node. -/

namespace Solcore.Prove.Load

open Lean Meta Elab Command
open Frontend.SourceInference SourceSemantics Determinism

/-- Explain a node on which determinism's fault-mode check returned false. -/
private def failedCheck (node : Node) : String :=
  match node with
  | .expression n => match n.form with
    | .call _ _ (.declaration _) => "directLayoutOK failed on a qualified direct call with repeated requirement IDs"
    | _ => "admittedFormOK failed"
  | .statement n => match n.form with
    | .letDecl .. =>
      "binderOK failed on an initialized let (a quantified variable is absent from its type)"
    | .forLoop init _ _ _ =>
      if init.all itemOK then
        "binderOK failed on a for post-step let (a quantified variable is absent from its type)"
      else
        "binderOK failed on a for initializer let (a quantified variable is absent from its type)"
    | _ => "statementBindersOK failed"

/-- A spelling to look for inside the enclosing source statement. -/
private def formToken (source : TypedSource) (node : Node) : String := Id.run do
  match node with
  | .expression n => match n.form with
    | .call callee .. =>
      if let some (.expression ref) := source.nodes[callee.occurrence.index]? then
        if let .reference name _ := ref.form then return name
    | _ => pure ()
  | .statement _ =>
    if let some binder := node.initializedLetBinders.find? (fun b => !binderOK b) then
      return binder.name
  return ""

private inductive Refusal where
  | node (entry : Loaded) (body : String) (occurrence : Nat) (check token : String)
  | implementation (name : String) (check : String)

private def Refusal.message (r : Refusal) (sourceRoot : Option System.FilePath := none) : IO String := do
  match r with
  | .node entry body occurrence check token =>
    let location ← admissionLocation entry body occurrence token sourceRoot
    return s!"{body}, occurrence {occurrence}: {check}{location}"
  | .implementation name check => return s!"{name}: {check}"

/-- Only a failed body needs its individual occurrences and source location inspected. -/
private def refusal (entry : Loaded) (name : String) (source : Name) : MetaM Refusal := do
  let nodes ← nodeTerms source
  for (node, i) in nodes.zipIdx do
    if (← whnf (mkApp2 (mkConst ``nodeOK) (mkConst ``FormAdmission.withFaults) node)).isConstOf
        ``Bool.false then
      let check := (getStringValue? (← whnf (mkApp (mkConst ``failedCheck) node))).getD "nodeOK failed"
      let token := mkApp2 (mkConst ``formToken) (mkConst source) node
      let spelling := (getStringValue? (← whnf token)).getD ""
      return .node entry name i check ((nameParts spelling).getLastD spelling)
  throwError "could not locate the failed fault-admission check in {name}"

/-- Build the suffix proof from its numbered functions and methods, in program order. -/
private def ownAdmission (entry : Loaded) : MetaM (Except Refusal Expr) := do
  let mut checked := #[]
  let yes ← mkEqRefl (mkConst ``Bool.true)
  for (names, projection) in [(entry.definitions, ``FunctionDefinition.body),
      (entry.methods, ``MethodDefinition.body)] do
    for name in names do
      let fn := leanName entry.namespaceName name
      let source := fn ++ `source
      let result ← whnf (mkApp (mkConst ``faultFormsOK) (mkConst source))
      if result.isConstOf ``Bool.false then return .error (← refusal entry name source)
      unless result.isConstOf ``Bool.true do throwError "could not reduce faultFormsOK for {fn}"
      let body := mkApp (mkConst projection) (mkConst (fn ++ `definition))
      checked := checked.push (mkApp3 (mkConst ``checkedBody) body (mkConst (fn ++ `numbered)) yes)
  let own := mkConst entry.own
  return .ok (mkApp3 (mkConst ``catalogBodiesOK_of_checked) own
    (listExpr (mkConst ``CheckedBody) checked) (← mkEqRefl (mkApp (mkConst ``catalogBodyList) own)))

/-- Start with the deepest certified prefix. Plain loads in the remainder, including
the prelude, have the same numbering and can be checked here too. -/
private def admission (entry : Loaded) : MetaM (Except Refusal Expr) := do
  let env ← getEnv
  let entries := libraries.getState env
  let mut lower : Option (Expr × Expr) := none
  let mut unchecked := #[]
  for ns in (entry.under.push entry.namespaceName).reverse do
    let some lib := entries.find? (·.namespaceName == ns) | throwError "missing loaded library {ns}"
    let certificate := ns ++ `faultCatalog
    let program := mkConst lib.program
    if let some info := env.find? certificate then
      if ← isDefEq info.type (mkApp (mkConst ``FaultCatalog) program) then
        lower := some (program, mkConst certificate)
        break
    unchecked := unchecked.push lib
  for lib in unchecked.reverse do
    match ← ownAdmission lib with
    | .error message => return .error message
    | .ok bodies =>
      let own := mkConst lib.own
      let mut rows := #[]
      let yes ← mkEqRefl (mkConst ``Bool.true)
      for (name, impl) in lib.library.implementations do
        if !implementationOK impl then
          let why := if !(decide (impl.methods.map (·.name)).Nodup) then "duplicate method name"
            else "implementation parameter absent from its head and where predicates"
          return .error (.implementation name why)
        let signature := mkConst (leanName lib.namespaceName name ++ `signature)
        rows := rows.push (mkApp2 (mkConst ``checkedImpl) signature yes)
      let sigs := mkApp (mkConst ``Program.signatures) own
      let impls := mkApp3 (mkConst ``catalogImplsOK_of_checked) own (listExpr (mkConst ``CheckedImpl) rows)
        (← mkEqRefl (mkApp (mkConst ``Frontend.ProgramSignatures.implementations) sigs))
      let distinct := mkConst (lib.namespaceName ++ `distinct)
      let proof := match lower with
        | none => mkApp4 (mkConst ``faultCatalog_of_bodies) own distinct bodies impls
        | some (base, proof) => mkApp6 (mkConst ``faultCatalog_extend) base own proof distinct bodies impls
      lower := some (mkConst lib.program, proof)
  let some (_, proof) := lower | throwError "missing program for {entry.namespaceName}"
  return .ok proof

private def loadedNamespace (id : Ident) : CommandElabM Loaded := do
  let entries := libraries.getState (← getEnv)
  let some lib := (namesIn id.getId (← getCurrNamespace)).findSome? fun name =>
      entries.find? (·.namespaceName == name)
    | throwErrorAt id "no library is loaded as {id}"
  return lib

/-- State the checked certificate or warn and keep all the program's declarations. -/
def certify (id : Ident) : CommandElabM Unit := do
  let lib ← loadedNamespace id
  let certificate := lib.namespaceName ++ `faultCatalog
  match ← liftTermElabM (admission lib) with
  | .ok proof => liftTermElabM do
    unless proof.isConstOf certificate do
      addFact certificate (mkApp (mkConst ``FaultCatalog) (mkConst lib.program)) proof
  | .error why => logWarningAt id m!"{lib.namespaceName} has no fault catalog: {← why.message}"

/-- Certify an ordinary load, as the project loader does automatically. -/
elab "solcore_certify " id:ident : command => certify id

/-- Report fault admission for the entire loaded program, including its dependencies. -/
syntax "#solcore_admission " ident (" from " str)? : command

elab_rules : command
| `(#solcore_admission $id:ident $[from $root:str]?) => do
  let lib ← loadedNamespace id
  match ← liftTermElabM (admission lib) with
  | .ok _ => logInfoAt id m!"{lib.namespaceName} passes fault admission"
  | .error why =>
    let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
    let message ← why.message (root.map fun path => directory / path.getString)
    logInfoAt id m!"{lib.namespaceName} has no fault catalog: {message}"

end Solcore.Prove.Load
