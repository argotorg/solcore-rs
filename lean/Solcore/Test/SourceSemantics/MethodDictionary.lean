import Solcore.Frontend.SourceCompiler
import Solcore.SourceSemantics.ProgramCheckingSoundness
import Solcore.Test.SourceSemantics.SelectionHarness

/-! Five native frontend fixtures compare the complete compiler dictionary with the
semantic rule at the method and substitution actually selected by the compiler. -/
namespace Tests.MethodDictionary
open Solcore Frontend SourceInference SourceSemantics SourceSemantics.Dynamic

def workspace (decls : List String) : Workspace.RawWorkspace :=
  let source := String.intercalate "\n" (["pragma solcore;", "pragma no-patterson-condition;"] ++ decls)
  { entry := "main.solc", mainSources := [{ path := "main.solc", content := source }], externalLibraries := [] }

private def retained : TraitEvidence → TypedTraitResolution.Evidence
  | .assumption g => .byAssumption g
  | .implementation g i children => .byImpl g i (children.map retained)

private def receipt (decls : List String) (literal := false) : Except String (List Nat) := do
  let raw := workspace decls
  let loaded ← (loadProgram raw).mapError reprStr
  let checked ← (checkProgram raw 4096).mapError reprStr
  let seed := SourceCompiler.Seed.named loaded.workspace.entry.toModuleId "main"
  let compiled ← (SourceCompiler.compileChecked checked [seed] {
    checkingFuel := 4096, compilationFuel := 4096, specializationBudget := 1024 }).mapError reprStr
  let some caller := compiled.plan.specializations.head? | throw "no root"
  let some node := caller.function.typedBody.nodes.findSome? (fun
    | .expression n => match n.form with
      | .methodCall _ "probe" _ _ => some n
      | .fromIntegerLiteral .. => if literal then some n else none
      | _ => none
    | _ => none) | throw "no call"
  let operation := if literal then SourceCompilationPlan.checkedFromIntegerMethod else SourceCompilationPlan.checkedMethodCallMethod
  let selected ← (operation checked caller node []).mapError reprStr
  let actual ← (SourceCompilationPlan.operatorMethodRuntimeEvidence checked caller node selected).mapError reprStr
  let p := Program.ofChecked checked
  let method := selected.method
  let some i := p.signatures.implementation? method.id.implementation | throw "no implementation"
  let some m := i.methods.find? (·.id == method.id) | throw "no method signature"
  let some defn := p.methods.find? (·.id == m.id) | throw "no method definition"
  let .native pinned := defn.headerRecipe | throw "missing native recipe"
  unless pinned == checked.signatures.resolutionRules do throw "wrong producer rules"
  let sub := method.specialized.parameterSubstitution
  let children := method.implementationPremises.map MethodEvidence.evidence
  unless i.wherePredicates.map (ProgramPredicate.applyParameters sub) == children.map TraitEvidence.goal do
    throw "wrong child goals"
  let d := MethodDictionary.rows (method.methodPremises.map MethodEvidence.evidence)
  let projected ← if literal then pure (MethodDictionary.integer? m sub children) else do
    let some tr := p.signatures.trait? m.traitMethod.trait | throw "no trait"
    pure (MethodDictionary.method? p.signatures.resolutionRules defn.headerRecipe tr i m sub children d)
  let some entries := projected | throw "semantic rule refused"
  unless entries.map (fun row => (row.1, retained row.2)) == actual.map (fun tree => (tree.goal, tree)) do
    throw "different semantic dictionary"
  let ctx := declarationContext p.signatures caller.function.typedBody.owner [] caller.assumptions caller.function.solvedRequirements
  let dict := MethodDictionary.rows (actual.map MethodEvidence.evidence)
  if literal then
    unless (SelectionHarness.literal p ctx selected.primaryRequirement node.rawType dict sub).isSome do
      throw "no literal selection derivation"
  else
    let some (rid :: rest) := SourceCompilationPlan.ordinaryOwnedRequirements? node | throw "no method requirements"
    unless (SelectionHarness.ordinary p ctx [] m.name rid rest dict (fun _ => sub)).isSome do
      throw "no method selection derivation"
  return [method.traitPredicates.length, children.length, d.length, method.declaredPremises.length, actual.length]

private def marker := ["trait Mark<T> {}", "impl Mark<word> {}"]
private def caller := "function main(x: word) returns (word) { return probe(x); }"
def ownFromImpl := marker ++ [
  "trait Probe<T> { function probe(x: T) returns (T); }",
  "impl<A> Probe<A> where A: Mark { function probe(x: A) returns (A) where A: Mark { return x; } }", caller]
def headerOnly := marker ++ [
  "trait Probe<T> where T: Mark { function probe(x: T) returns (T); }",
  "impl Probe<word> { function probe(x: word) returns (word) { return x; } }", caller]
private def two := marker ++ ["trait Tag<T> {}", "impl Tag<word> {}"]
def skipped := two ++ [
  "trait Probe<T> { function probe(x: T) returns (T) where T: Mark, T: Tag; }",
  "impl<A> Probe<A> { function probe(x: A) returns (A) where A: Tag { return x; } }", caller]
def headerBeforeOther := two ++ [
  "trait Probe<T> where T: Mark { function probe(x: T) returns (T); }",
  "impl<A> Probe<A> where A: Mark, A: Tag { function probe(x: A) returns (A) { return x; } }", caller]
def literalOwn := ["enum Tagged<a> { T(word) }",
  "function untagged<a>(t: Tagged<a>) returns (word) { match (t) { case Tagged.T(w) { return w; } } }",
  "impl<a> Int<Tagged<a>> where a: Int { function fromInteger(comptime x: integer) returns (Tagged<a>) where a: Int { let w: comptime<word> = wordFromInteger(x); return Tagged.T(w); } }",
  "function main(x: word) returns (word) { let t: Tagged<word> = 5; return untagged(t); }"]

#guard (receipt ownFromImpl).toOption == some [0, 1, 0, 1, 2]
#guard (receipt skipped).toOption == some [0, 0, 2, 1, 1]
#guard (receipt literalOwn true).toOption == some [0, 1, 0, 1, 2]
#guard (receipt headerOnly).toOption == some [1, 1, 0, 0, 2]
#guard (receipt headerBeforeOther).toOption == some [1, 2, 0, 0, 3]

end Tests.MethodDictionary
