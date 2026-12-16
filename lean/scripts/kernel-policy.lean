import Solcore.Prove.Tactic.Test.Axioms

/-! The proof policy over built modules: `lake env lean --run scripts/kernel-policy.lean M…`
imports the modules `M…` and fails unless every constant they declare passes
`Solcore.Prove.Tactic.Test.dependencyProblems`. `scripts/check-kernel.mjs` passes the protected
modules. -/

open Lean Solcore.Prove.Tactic.Test

/-- Project constants with a defect that theorems reach, accepted with the reason. Each is code
Lean's `deriving` generates for a nested inductive type as a definition without a checked body,
so the kernel sees an opaque constant; a proof holds for whatever that constant is. An entry the
check no longer meets is an error, so that the list stays exact. -/
def accepted : List (Name × String) := [
  (`Solcore.Core.instReprValue.repr, "derived Repr: its value is only text"),
  (`Solcore.Evm.Yul.instReprBlock.repr_2, "derived Repr: its value is only text"),
  (`Solcore.Frontend.SourceInference.instReprConstantValue.repr_1,
    "derived Repr: its value is only text"),
  (`Solcore.Frontend.SourcePrelude.Callable.instBEqShape.beq,
    "derived BEq of a nested type: callable shapes are compared by it, and no theorem states \
    what it returns")]

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  if modules.isEmpty then
    IO.eprintln "usage: kernel-policy.lean MODULE..."
    return 2
  let env ← importModules (modules.map fun module => { module }).toArray {}
  let protectedModules : NameSet := modules.foldl (·.insert ·) {}
  let mut proofs := #[]
  let mut others := #[]
  let mut missing := #[]
  for module in modules do
    unless env.header.moduleNames.contains module do missing := missing.push module
  for (name, _) in env.constants.map₁ do
    if let some module := moduleOf? env name then
      if protectedModules.contains module then
        match env.find? name with
        | some (.thmInfo _) => proofs := proofs.push name
        | _ => others := others.push name
  unless missing.isEmpty do
    IO.eprintln s!"modules not loaded: {missing}"
    return 1
  let found := dependencyProblems env proofs others
  let problems := found.filter fun (name, _) => !(accepted.any (·.1 == name))
  let stale := accepted.filter fun (name, _) => !(found.any (·.1 == name))
  unless problems.isEmpty && stale.isEmpty do
    IO.eprintln s!"the proof policy refuses {problems.size} constants:"
    for (_, problem) in problems do IO.eprintln problem
    for (name, _) in stale do IO.eprintln s!"{name} is accepted but no longer found"
    return 1
  IO.println s!"proof policy: {proofs.size} theorems and {others.size} other constants of \
    {modules.length} modules checked"
  for (name, reason) in accepted do
    IO.println s!"  accepted, reached from a theorem: {name}: {reason}"
  let reached := reach env proofs
  let unreached := others.filter (!reached.contains ·)
  for (defect, count) in unreachedDefects env unreached do
    IO.println s!"  accepted, no theorem reaches them: {count} that {defect}"
  return 0
