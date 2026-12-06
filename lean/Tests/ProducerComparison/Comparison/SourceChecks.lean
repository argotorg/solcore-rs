import Comparison.Survey
import Solcore.Frontend.SourceChecks
import Solcore.Frontend.StandardWorkspace

/-! Compile-time comparison on written generic functions, before specialization. -/
namespace Comparison
open Lean Solcore Solcore.Frontend Solcore.Frontend.SourceChecks

private def diagnosticJson (d : SourceChecks.Diagnostic) : Json :=
  let position (s : Solcore.Syntax.SourceSpan) := #[s.startByte, s.endByte]
  json% {code:$(d.code), span:$(position d.span), related:$(d.related.map position)}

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
    for f in written d marks do
      let head := heads.find? (·.source.span == f.span)
      let ctx := match head with
        | some s => contextFor env sigs s d
        | none => {environment := env, signatures := sigs, scope := .ofDeclaration d}
      let a := actions f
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
      let extra := if coverage == "written" then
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
        phase:$(coverage), uncheckedPlaces:$(places), isolatedFlow:$(extra.map diagnosticJson), reason:$(reason)})

end Comparison
