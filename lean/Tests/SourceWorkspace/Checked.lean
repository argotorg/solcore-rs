import Sol.Main

open Lean Elab Term Solcore.Frontend StandardWorkspace

private def writtenBodies (d : ProgramDeclaration) : Nat :=
  match d.source.value with
  | .function _ => 1
  | .impl i => i.value.methods.length
  | _ => 0

-- This term can be elaborated in a fresh module solely from the imported checker result.
elab "checkedProjectNames%" : term => do
  let some checked := checkedProject? (← getEnv) `Sol.Main
    | throwError "the native checker's result did not reach the downstream proof module"
  let written := (checked.environment.declarations.filter
    (·.id.moduleId.library == .standard)).foldl (· + writtenBodies ·) 0
  let bodies := (checked.functions.filter (·.declaration.moduleId.library == .standard)).length +
    (checked.methods.filter (·.id.implementation.moduleId.library == .standard)).length
  unless written != 0 && bodies == written do
    throwError "the checked program holds {bodies} of std's {written} written bodies"
  let declarations := checked.functions.filterMap (checked.environment.declaration? ·.declaration)
  let rows := declarations.filterMap fun d => do
    guard (d.id.moduleId.library == .main)
    return d.id.moduleId.path.render ++ "." ++ (← d.name)
  return toExpr rows.mergeSort

def namesReadByProof : List String := checkedProjectNames%

-- With the shipped std (the edit stages import a one-function std instead), the checked std holds
-- the four `Generic` implementations the compiler derives in `std.dispatch`, under its names.
elab "checkedStdDerived%" : term => do
  let some std := checkedStandard? (← getEnv) | throwError "no checked std"
  unless std.environment.modules.any (·.id.path.render == "dispatch") do
    return toExpr ([] : List String)
  let paths := FullSourceChecking.derivedGenericPaths std.environment std.signatures
  let names := paths.map fun (id, path) => ".".intercalate (id.moduleId.path.render :: path)
  unless names == ["dispatch.Contract.impl#Generic", "dispatch.Method.impl#Generic",
      "dispatch.Fallback.impl#Generic", "dispatch.TupleValue.impl#Generic"] do
    throwError "std's derived implementations: {names}"
  return toExpr names

def stdDerived : List String := checkedStdDerived%
theorem projectIncludesIdentity : "main.identity" ∈ namesReadByProof := by decide
