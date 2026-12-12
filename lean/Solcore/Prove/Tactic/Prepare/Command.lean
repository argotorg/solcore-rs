import Solcore.Prove.Tactic.Prepare.Forms

/-!
# `solcore_prepare`

`solcore_prepare X.definition as A [in base] [at types] [with dictionary]` prepares the loaded
body `X` at the type arguments `types` and the closed dictionary, over every extension of the
program `base` (the library that loads `X` by default):

* `A.body`, `A.evidence`, `A.instantiation` (a function's), `A.source` and `A.parameters` (the
  context after its inputs) are definitions;
* `A.roots`, `A.covers`, `A.extendsInputs`, `A.inputs`, `A.resultType`, `A.source_eq`,
  `A.instance_eq` (a function's) are the facts its entry needs;
* each node's facts (`Prepare/Forms.lean`) follow, and the entry `Prepared` records the rules
  (`Prepare/Registry.lean`).

`solcore_prepare X.signature as A at types` adds only `A.instantiation`, for a call's identity.
`C.contract["method"]` names the definition of a contract's source function.
-/

namespace Solcore.Prove.Tactic.Prepare
open Lean Meta Elab Command
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
open Helpers

/-- Prepare `body` (its source `specialized`, the loaded source under the substitution) as `name`:
its entry facts, then each node's lookup and each site's facts. -/
def prepareBody (name : Name) (p body dict specialized : Expr) (isFunction : Bool) : GenM Prepared := do
  let srcOf := field ``BodyInstance.source body
  let src ← dataDef (name ++ `source) specialized
  let ctx := field ``BodyInstance.context body
  let inputs := field ``TypedSource.inputs src
  let inputData ← loadedTerm inputs
  let rootOp := field ``statementRoots? (field ``TypedSource.roots srcOf)
  let _ ← someFact (name ++ `roots) rootOp (← loadedTerm (← valueOfSome rootOp))
  let _ ← boolFact (name ++ `covers) (mkApp2 (mkConst ``evidenceCovers) ctx dict)
  let op := mkApp3 (mkConst ``extendBinders?) (field ``TypedSource.owner srcOf) ctx
    (field ``TypedSource.inputs srcOf)
  let mut lexical := ctx
  for binder in ← listLiteral inputData do
    lexical ← mkAppM ``SourceSemantics.Context.withLocal #[lexical, field ``TypedBinder.id binder,
      field ``TypedBinder.scheme binder, field ``TypedBinder.schemeRequirements binder]
  let parameters ← dataDef (name ++ `parameters) lexical
  let _ ← someFact (name ++ `extendsInputs) op parameters
  let rules : Array Rule := #[.fact (← fact (name ++ `source_eq) srcOf src),
    .fact (← fact (name ++ `inputs) inputs inputData),
    .fact (← fact (name ++ `resultType) (field ``BodyInstance.resultType body)
      (← loadedTerm (field ``BodyInstance.resultType body)))]
  let nodes ← loadedElements (field ``TypedSource.nodes src)
  let mut b : Build := ⟨name, p, dict, src, parameters, nodes, rules, {}⟩
  let original := specialized.appArg!
  let subst := specialized.getAppArgs[0]!
  let oldNodes ← Load.nodeTerms original.constName!
  for i in [:nodes.size] do b ← lookup b original subst oldNodes[i]! nodes[i]! i
  for site in ← loadedElements (field ``sites src) do b ← prepareSite b site
  return ⟨name, b.rules, isFunction, (← read).base.constName!⟩

/-- Prepare the loaded definition `owner` at `types` and `evidence` as `name`; `none` when only
its signature is wanted. -/
def prepare (name owner : Name) (p types evidence : Expr) (library : Load.Loaded)
    (signatureOnly : Bool) : GenM (Option Prepared) := do
  let sig := mkConst (owner ++ `signature)
  let defn := mkConst (owner ++ `definition)
  let types ← loadedTerm types
  let count := (← listLiteral types).size
  let dict ← dataDef (name ++ `evidence) (← loadedTerm evidence) true
  let function := (← inferType sig).isConstOf ``ProgramFunctionSignature
  let (body, subst) ← if function then do
    let params := field ``ConstrainedDeclarationScheme.parameters (field ``ProgramFunctionSignature.scheme sig)
    unless (← listLiteral (← loadedTerm params)).size == count do throwError "wrong number of function type arguments"
    let inst ← dataDef (name ++ `instantiation) (← loadedTerm (mkApp2 (mkConst ``instantiate) sig types)) true
    if signatureOnly then return none
    let body ← dataDef (name ++ `body) (mkApp3 (mkConst ``functionBodyInstance) p defn inst) true
    let _ ← someFact (name ++ `instance_eq) (mkApp2 (mkConst ``functionInstance?) p inst) body
    pure (body, field ``DeclarationInstantiation.parameterSubstitution inst)
  else do
    if signatureOnly then throwError "prepare a method at its loaded definition"
    let some (_, impl, _) := library.library.methodFunctions.find? fun (fn, _, _) =>
      Load.leanName library.namespaceName fn == owner | throwError "no loaded method {owner}"
    let some (_, implSig) := library.library.implementations.find? (·.1 == impl)
      | throwError "missing implementation {impl}"
    let impl := mkConst (Load.leanName library.namespaceName impl ++ `signature)
    let params ← listLiteral (← loadedTerm (field ``ProgramImplementationSignature.parameters impl))
    let own ← listLiteral (← loadedTerm (field ``ProgramImplMethodSignature.typeParameters sig))
    unless params.size + own.size == count do throwError "wrong number of method type arguments"
    let subst ← mkAppM ``List.zip #[Load.listExpr (mkConst ``TypeSystem.TypeParameterId) (params ++ own), types]
    let subst ← loadedTerm subst
    let body ← match implSig.head.trait with
      | .builtin .int => pure (mkApp5 (mkConst ``Eval.fromIntegerBodyInstance) p impl sig defn subst)
      | .declaration trait => do
        let some (_, traitId) := library.ids.find? (·.1 == Load.idPlaceholder trait)
          | throwError "missing trait for {owner}"
        let entry := mkApp4 (mkConst ``MethodEntry.mk) impl (mkConst (traitId.getPrefix ++ `signature)) sig defn
        pure (mkApp3 (mkConst ``methodBodyInstance) p entry subst)
    pure (← dataDef (name ++ `body) body true, subst)
  let src := mkApp2 (mkConst ``StructuralSubstitution.applyTypedSource) subst (mkConst (owner ++ `source))
  return some (← prepareBody name p body dict src function)

/-- Prepare a loaded definition at explicit type arguments and a closed dictionary.
A signature supplies just the call identity. `C.contract["method"]` obtains the definition
from the contract's source-function table. The optional program is the base of the extensions. -/
syntax "solcore_prepare " ident ("[" str "]")? " as " ident (" in " ident)? (" at " term)?
  (" with " term)? : command

elab_rules : command
  | `(solcore_prepare $id:ident $[[$methodName:str]]? as $label:ident $[in $program:ident]? $[at $tys:term]?
       $[with $ev:term]?) => do
    let entry ← liftTermElabM do
      let constant ← realizeGlobalConstNoOverloadWithInfo id
      let ns := (← getCurrNamespace) ++ label.getId
      let constant ← match methodName with
        | none => pure constant
        | some name => do
          let contract := mkConst constant
          unless (← inferType contract).isConstOf ``Load.ContractInfo do
            throwErrorAt id "expected a loaded contract"
          let query := mkApp2 (mkConst ``Load.ContractInfo.sourceFunction?) contract (toExpr name.getString)
          let found ← whnf query
          unless found.isAppOf ``Option.some do throwErrorAt name "contract {constant} has no source function {name}"
          let result := found.appArg!
          let some decl := result.constName? | throwErrorAt name "expected a loaded function identity"
          Load.addFact (ns ++ `sourceFunction) (← mkEq query (← mkSome (← inferType result) result))
            (← reflSome result)
          pure (decl.getPrefix ++ `definition)
      let owner := constant.getPrefix
      unless constant.getString! == "definition" || constant.getString! == "signature" do
        throwErrorAt id "expected a loaded definition or function signature"
      let libraries := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf owner)
      let some lib := libraries.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
        | throwErrorAt id "no loaded library owns {constant}"
      let p ← match program with
        | some p => mkConst <$> realizeGlobalConstNoOverloadWithInfo p
        | none => pure (mkConst lib.program)
      let read (arg : Option Term) (type : Expr) : TermElabM Expr := do
        let stx ← match arg with | some arg => pure arg | none => `([])
        Term.elabTermAndSynthesize stx (some type) >>= instantiateMVars
      let types ← read tys (Load.listType (mkConst ``TypeSystem.Ty))
      let dict ← read ev (mkConst ``EvidenceEnvironment)
      withLocalDeclD `tail (mkConst ``SourceSemantics.Program) fun tail => do
        let program := mkApp2 (mkConst ``Program.extend) p tail
        (prepare ns owner program types dict lib (constant.getString! == "signature")).run ⟨p, tail, program⟩
    if let some entry := entry then modifyEnv (Tactic.prepared.addEntry · entry)

end Solcore.Prove.Tactic.Prepare

namespace Solcore.Prove.Tactic

@[deprecated Eval.fromIntegerBodyInstance (since := "2026-12-12")]
abbrev fromIntegerBodyInstance := @Eval.fromIntegerBodyInstance

end Solcore.Prove.Tactic
