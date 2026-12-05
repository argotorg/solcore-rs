import Sol.Main

open Lean Elab Term Solcore.Frontend.StandardWorkspace

-- This term can be elaborated in a fresh module solely from the imported checker result.
elab "checkedProjectNames%" : term => do
  let some checked := (checkedProjects.getState (← getEnv)).find? `Sol.Main
    | throwError "the native checker's result did not reach the downstream proof module"
  let declarations := checked.functions.filterMap (checked.environment.declaration? ·.declaration)
  unless declarations.any (fun d => d.id.moduleId.library == .standard && d.name == some "id") do
    throwError "missing checked std body"
  let rows := declarations.filterMap fun d => do
    guard (d.id.moduleId.library == .main)
    return d.id.moduleId.path.render ++ "." ++ (← d.name)
  return toExpr rows.mergeSort

def namesReadByProof : List String := checkedProjectNames%
theorem projectIncludesIdentity : "main.identity" ∈ namesReadByProof := by decide
