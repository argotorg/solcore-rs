import Comparison.Survey
import Solcore.Frontend.SourceChecks
import Solcore.Frontend.StandardWorkspace

/-! Compile-time comparison on written generic functions, before specialization. -/
namespace Comparison
open Lean Solcore Solcore.Frontend Solcore.Frontend.SourceChecks

/-- The executable comparison uses strict headers and checks each written body with the
full-source entry points. Survey-only and pre-validation observations never enter a run. -/
def checkExecutableSource (loaded : LoadedProgram) : Except String CheckedProgram := do
  let env := (loaded.withSourceProfile .fullSource).environment
  let imports := programImportErrors env loaded.workspace.entry.toModuleId
  unless imports.isEmpty do throw (reprStr imports)
  let parameters := env.declarations.flatMap fun d => checkDeclarationParameters d.source
  unless parameters.isEmpty do throw (reprStr parameters)
  let sigs ← (buildProgramSignatures env).mapError reprStr
  let _ ← (validateProgramSignatureFormation sigs).mapError reprStr
  let supers := missingSuperclassErrors sigs
  unless supers.isEmpty do throw (reprStr supers)
  let check (f : ProgramFunctionSignature) := do
    let some d := env.declaration? f.id | throw s!"missing declaration for {f.name}"
    let ctx := contextFor env sigs f d
    let tree := actions f.source
    let pre := beforeInference ctx f.source tree
    unless pre.isEmpty do throw (reprStr pre)
    let body ← (SourceInference.checkFullSourceFunctionBody env sigs f).mapError reprStr
    let post := afterInference ctx f.source tree body.typedBody
    unless post.isEmpty do throw (reprStr post)
    return body
  let functions ← sigs.functions.mapM check
  let methods ← (implementationMethodCheckTargets sigs).mapM fun t => do
    let f ← match sigs.trait? t.method.traitMethod.trait with
      | some trait => pure (t.implementation.functionSignatureOfMethodWithTrait trait t.method)
      | none =>
        unless t.implementation.head.trait == .builtin .int do throw "missing method trait"
        pure (t.implementation.functionSignatureOfMethod t.method)
    return {id := t.method.id, checked := ← check f, headerRules := sigs.resolutionRules}
  let ambiguous := ambiguousGivenErrors sigs functions methods
  unless ambiguous.isEmpty do throw (reprStr ambiguous)
  return ⟨env, sigs, functions, methods⟩

open Solcore.Frontend.SourceInference Solcore.TypeSystem in
/-- An already-annotated nominal declaration uses the same initializer as late inference
and SAIL loading, down to the instantiation and the allocated expression occurrence. -/
theorem annotatedSingleton_agrees (context : Context) (type : Ty) (data : ProgramDataSignature)
    (args : List Ty) (ctor : ProgramDataConstructorSignature)
    (span : Solcore.Syntax.SourceSpan) (state : State)
    (nominal : Detail.nominalTypeParts? type = some (data.id, args))
    (catalog : context.signatures.dataType? data.id = some data) (single : data.constructors = [ctor])
    (empty : ctor.payloadTypes = []) (arity : args.length = data.parameters.length) :
    let form := ExpressionForm.constructor ⟨ctor.id, data.parameters.zip args, [], type⟩ []
    SourceChecks.Singleton.initializer type context.signatures.dataType? = .ok (some form) ∧
      Detail.singletonInitializer context type span state =
        (some state.allocateExpressionId.1, state.allocateExpressionId.2.recordNode
          (.expression {id := state.allocateExpressionId.1, span, type, form})) := by
  have nonunit : type ≠ .unit := by
    rintro rfl
    contradiction
  simp [SourceChecks.Singleton.initializer, Detail.singletonInitializer, nominal, catalog,
    single, empty, arity, nonunit, beq_iff_eq]

example (lookup) :
    Singleton.initializer .unit lookup = .ok (some (.tuple [])) := rfl

example (lookup) (left right) :
    Singleton.initializer (.product left right) lookup = .ok none := rfl

example (lookup) (parameter) :
    Singleton.initializer (.parameter parameter) lookup = .ok none := rfl

/-- The inference entry itself must reject a missing comptime initializer before either
the early nominal constructor or the late unit initializer can produce a value. -/
private def checkComptimeSingletons : Except String Unit := do
  let source := include_str "../corpus/source-checks/exempt-comptime/main.sol"
  let loaded ← (loadProgram ⟨"main.sol", [⟨"main.sol", source⟩], []⟩).mapError reprStr
  let env := (loaded.withSourceProfile .fullSource).environment
  let sigs ← (buildProgramSignatures env).mapError reprStr
  for (name, position) in [("noInit", "[49, 69)"), ("noMarker", "[143, 167)")] do
    let some f := sigs.functions.find? (·.name == name) | throw s!"missing {name}"
    let .error (.unsupportedStatement message) := SourceInference.checkFullSourceFunctionBody env sigs f
      | throw s!"{name} should refuse the comptime declaration"
    unless message.startsWith s!"SC0409 at {position}:" do throw message

#eval IO.ofExcept checkComptimeSingletons

private def diagnosticJson (d : SourceChecks.Diagnostic) : Json :=
  let position (s : Solcore.Syntax.SourceSpan) := #[s.startByte, s.endByte]
  let row := json% {code:$(d.code), span:$(position d.span), related:$(d.related.map position)}
  if d.additionalRelated.isEmpty then row else row.setObjVal! "additionalRelated" (toJson (d.additionalRelated.map position))

private def independentFlow (ctx : SourceInference.Context) (f : Solcore.Syntax.FunctionDecl) (a : Action) :
    List SourceChecks.Diagnostic :=
  let annotated := a.collect (fun _ node => match node with
    | .declare _ n (some t) false => [(n.span, (resolveProgramTypeExpr ctx.environment ctx.scope t).toOption)]
    | _ => []) false
  DefiniteAssignment.checkWithTypes ctx f a fun span => (annotated.lookup span).join

/-- Observe the real body after unification and numeric defaulting. A later operator or
evidence check may refuse it; a diagnostic observation is never published as a checked program. -/
private def beforeValidation (ctx : SourceInference.Context) (s : ProgramFunctionSignature) :
    Except SourceInference.Error SourceInference.TypedSource := do
  let finish : SourceInference.Context → TypeSystem.Ty → SourceInference.State →
      List SourceInference.NodeId → Except SourceInference.Error SourceInference.Result :=
    fun c t state roots => do
      let state ← SourceInference.Detail.defaultTargets c state
      let sub := state.inference.substitution
      return ⟨state.resolve t, sub, [], (state.toTypedSource roots).applySubstitution sub⟩
  let r ← (collector% Solcore.Frontend.SourceInference.checkFunctionBodyResult)
    (profile := ⟨true⟩) ctx.environment ctx.signatures s 1024 finish
  return r.typedSource

/-- Compare the native tree on either side of lexical resolution. A closed block
can also be compared when its enclosing generic method has no formable header. -/
private def unchangedAssemblies (ctx : SourceInference.Context) (head : Option ProgramFunctionSignature)
    (owner : Resolved.DeclarationId) (f : Solcore.Syntax.FunctionDecl) (written : List (List Syntax.YulStmt)) :
    Except String (Nat × Nat) := do
  let name := f.value.signature.name.value
  let check (b : Evm.Yul.Block) : Except String Unit := do
    unless (← SourceInference.AssemblyNames.resolve b) == b do throw s!"std assembly changed in {name}"
  if let some raw := head.bind fun s => (beforeValidation ctx s).toOption then
    let mut count := 0
    for node in raw.nodes do
      if let .statement ⟨_, _, _, .assembly _ b⟩ := node then
        check b
        count := count + 1
    unless count == written.length do throw s!"assembly inventory changed in {name}"
    return (count, 0)
  for ss in written do
    let (.assembly [] b, _, _) ←
      (SourceInference.NativeAssembly.infer (f.span.length + 1) ss (.initial owner)).mapError reprStr
      | throw s!"assembly in unavailable body {name} requires a source capture"
    check b
  return (written.length, written.length)

private def unnamed (span : Solcore.Syntax.SourceSpan) (name : String)
    (params : Solcore.Syntax.DelimitedList Solcore.Syntax.FunctionParameter) (body : Solcore.Syntax.Block)
    (marks : List Solcore.Syntax.SourceSpan) : Solcore.Syntax.FunctionDecl :=
  let sig := ⟨span, ⟨span, name⟩, none, params, ⟨none, none⟩, none, none⟩
  ⟨span, ⟨sig, body, marks⟩⟩

private def written (d : ProgramDeclaration) (marks : List Solcore.Syntax.SourceSpan) :
    List Solcore.Syntax.FunctionDecl :=
  match d.source.value with
  | .function f => [f]
  | .impl i => i.value.methods.map (·.value.declaration)
  | .contract c => c.value.members.filterMap fun m =>
    match m.value with
    | .function f => some f
    | .constructor f => some (unnamed f.span "constructor" f.value.parameters f.value.body marks)
    | .fallback f => some (unnamed f.span "fallback" f.value.parameters f.value.body marks)
    | _ => none
  | _ => []

private def unnamedMarks (mod : Workspace.RawSourceFile) : IO (List Solcore.Syntax.SourceSpan) := do
  let file : Solcore.Syntax.SourceFile := ⟨⟨.main, mod.path⟩, mod.content⟩
  let (blanked, blocks) ← IO.ofExcept ((Solcore.Syntax.Unchecked.prepare file).mapError reprStr)
  let parsed ← IO.ofExcept ((Solcore.Syntax.Parser.parse blanked).mapError reprStr)
  let (_, marks) ← IO.ofExcept ((markWithComptimeLets (4 * file.sourceBytes + 4) blocks parsed.parsed).mapError reprStr)
  return marks

private def contractFields (ctx : SourceInference.Context) (d : ProgramDeclaration) : List (String × TypeSystem.Ty) :=
  match d.source.value with
  | .contract c => c.value.members.filterMap fun m => match m.value with
    | .field field => some (field.value.name.value,
        ((resolveProgramTypeExpr ctx.environment ctx.scope field.value.type).toOption).getD .error)
    | _ => none
  | _ => []

def sourceCheckRows (j : Json) : IO Unit := do
  let std ← IO.ofExcept ((StandardWorkspace.prepareStandard (← rawFiles j "std")).mapError reprStr)
  let raw : Workspace.RawWorkspace := ⟨← IO.ofExcept (j.getObjValAs? String "sourceEntry"), ← rawFiles j "sources", []⟩
  let loaded ← IO.ofExcept ((StandardWorkspace.load raw std).mapError reprStr)
  let env := (loaded.withSourceProfile .fullSource).environment
  let sigs := surveySignatures env
  if (j.getObjValAs? Bool "qualifiedNames").toOption == some true then ids env sigs
  let stdOnly := (j.getObjValAs? Bool "standard").toOption.getD false
  let heads := sigs.functions ++ (implementationMethodCheckTargets sigs).map fun t =>
    match sigs.trait? t.method.traitMethod.trait with
    | some trait => t.implementation.functionSignatureOfMethodWithTrait trait t.method
    | none => t.implementation.functionSignatureOfMethod t.method
  if stdOnly then
    let strict := match buildProgramSignatures env with
      | .ok _ => []
      | .error es => es.map reprStr
    let files := (std.files.map (·.source.path)).filter (·.endsWith ".sol")
    let count := (heads.filter (·.id.moduleId.library == .standard)).length
    emit (json% {kind:"headers", errors:$(strict), files:$(files), formable:$(count)})
  let mut marks := []
  for mod in raw.mainSources do
    if env.declarations.any (fun d => d.id.moduleId.library == .main && d.source.span.source.path == mod.path &&
        (match d.source.value with | .contract _ => true | _ => false)) then
      marks := marks ++ (← unnamedMarks mod)
  for d in env.declarations do
    if (d.id.moduleId.library == .standard) != stdOnly then continue
    if let .trait t := d.source.value then
      for m in t.value.methods do
        let sig := m.value.signature
        let errors := checkParameterList sig.parameters
        unless errors.isEmpty do
          let name := t.value.name.value ++ "." ++ sig.name.value
          emit (json% {kind:"signature", entry:$(moduleName d.id.moduleId ++ "." ++ name),
            name:$(name), file:$(m.span.source.path), status:"checkRejected", phase:"beforeInference",
            diagnostics:$(errors.map diagnosticJson), isolatedFlow:[], uncheckedPlaces:[], reason:""})
    for f in written d marks do
      let head := heads.find? (·.source.span == f.span)
      let ctx := match head with
        | some s => contextFor env sigs s d
        | none => {environment := env, signatures := sigs, scope := .ofDeclaration d}
      let a := actions f
      let blocks := a.collect (fun _ x => match x with | .assembly ss => [ss] | _ => []) false
      let (assemblyCount, closedCount) ←
        if stdOnly && !blocks.isEmpty then
          IO.ofExcept (unchangedAssemblies ctx head d.id f blocks)
        else pure (0, 0)
      let writtenPlaces := a.collect (fun _ node => match node with
        | .place lhs _ => [lhs.span]
        | _ => []) false
      let fields := contractFields ctx d
      let pre := beforeInference ctx f a fields
      let (status, diagnostics, reason, coverage) := Id.run do
        if !pre.isEmpty then return ("checkRejected", pre, "", "beforeInference")
        let some s := head | return ("missingHeader", [], "", "written")
        match SourceInference.checkFullSourceFunctionBody env sigs s with
        | .error e =>
          if stdOnly && writtenPlaces.isEmpty then
            return ("inferenceRefusal", [], reprStr e, "written")
          match beforeValidation ctx s with
          | .error _ => return ("inferenceRefusal", [], reprStr e, "written")
          | .ok typed =>
            let issues := afterInference ctx f a typed
            return (if issues.isEmpty then "inferenceRefusal" else "checkRejected",
              issues, reprStr e, "afterUnification")
        | .ok c =>
          let ds := afterInference ctx f a c.typedBody
          return (if ds.isEmpty then "checkAccepted" else "checkRejected", ds, "", "checkedBody")
      let extra := if coverage == "written" || diagnostics.any (·.code == "SC0251") then
          independentFlow ctx f a else []
      let places := if coverage == "written" && !writtenPlaces.isEmpty then
          (WholeMapping.declaredWrites ctx a (WholeMapping.rootsFor ctx f fields)).filterMap (fun (lhs, ty) =>
            if ty.isSome then none else some #[lhs.startByte, lhs.endByte]) else []
      let owner : String := match d.source.value with
        | .contract c => moduleName d.id.moduleId ++ "." ++ c.value.name.value
        | .impl _ => idKey d.id
        | _ => moduleName d.id.moduleId
      emit (json% {kind:"body", entry:$(owner ++ "." ++ f.value.signature.name.value), name:$(f.value.signature.name.value), file:$(f.span.source.path),
        owner:$(idKey d.id), start:$(f.span.startByte), stop:$(f.span.endByte),
        status:$(status), diagnostics:$(diagnostics.map diagnosticJson),
        phase:$(coverage), unchangedAssemblyBlocks:$(assemblyCount), closedAssemblyBlocks:$(closedCount),
        uncheckedPlaces:$(places), isolatedFlow:$(extra.map diagnosticJson), reason:$(reason)})

end Comparison
