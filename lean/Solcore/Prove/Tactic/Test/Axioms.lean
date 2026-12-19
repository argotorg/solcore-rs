import Lean.Elab.Command
import Lean.AddDecl
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.NoncomputableAttr

/-! The proof policy, checked on the elaborated declarations rather than on the source text.

`dependencyProblems env proofs others` follows every constant the roots reach through types and
values, in every module. It reports each assumption reached beyond Lean's three (`propext`,
`Classical.choice`, `Quot.sound`): the placeholder of a missing proof, a declared assumption, and
those that native evaluation brings in, both the two of Lean's reflection and the ones a native
decision generates. From the `proofs` it also reports each constant reached from a module outside
Lean's own toolchain whose executed code may differ from the code the kernel checked or that the
kernel does not check as a definition: one Lean does not mark safe, a definition without a
checked body, an opaque constant, one with an alternative or an external implementation, and one
without executable code.

`#solcore_check_axioms a b …` makes these checks from the named declarations. As the kernel's
checking may have been switched off by an option where a declaration was added, it also adds a
copy of each theorem and definition of the current file that they reach, with checking on.

`scripts/kernel-policy.lean` makes the checks from every constant of the protected modules, the
theorems among them as `proofs`; `scripts/check-kernel.mjs` runs it. An `example` adds no
constant, so it is in neither: the kernel checks it when it is elaborated, and the source scan of
`check-kernel.mjs` refuses the forms that bring native evaluation or an unchecked hole by name.
A declaration imported from another module was checked by the kernel when that module was built,
unless an option switched it off there: the toolchain's `leanchecker` replays the built modules
through the kernel. -/

namespace Solcore.Prove.Tactic.Test
open Lean Elab Command

/-- The axioms a checked theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A module of Lean's own toolchain, whose constants are trusted as it ships them. -/
def toolchainModule (module : Name) : Bool :=
  module.getRoot ∈ [`Init, `Std, `Lean, `Lake]

/-- The module a constant comes from; `none` for a constant of the file being elaborated. -/
def moduleOf? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index => env.header.moduleNames[index.toNat]!

/-- Why a constant outside Lean's toolchain may not stand under a checked proof, if it may not. -/
def projectDefect? (env : Environment) (name : Name) (info : ConstantInfo) : Option String :=
  let uncheckedBody : Bool := match info with
    | .defnInfo d => d.safety != .safe
    | _ => false
  let opaqueConstant : Bool := match info with
    | .opaqueInfo _ => true
    | _ => false
  if info.isUnsafe then some "is not marked safe"
  else if uncheckedBody then some "is a definition without a checked body"
  else if opaqueConstant then some "is opaque"
  else if (Compiler.getImplementedBy? env name).isSome then
    some "has an alternative implementation"
  else if isExtern env name then some "has an external implementation"
  else if isNoncomputable env name then some "has no executable code"
  else none

/-- Every constant the `roots` reach through types and values, each with the constant it was
first reached from (a root with itself), added to `parent`. -/
def reach (env : Environment) (roots : Array Name) (parent : Std.HashMap Name Name := {}) :
    Std.HashMap Name Name := Id.run do
  let mut parent := parent
  let mut stack := #[]
  for root in roots do
    unless parent.contains root do
      parent := parent.insert root root
      stack := stack.push root
  while 0 < stack.size do
    let name := stack.back!
    stack := stack.pop
    if let some info := env.find? name then
      for used in info.getUsedConstantsAsSet do
        unless parent.contains used do
          parent := parent.insert used name
          stack := stack.push used
  return parent

/-- The way from a root to `name`, root first. -/
def pathTo (parent : Std.HashMap Name Name) (name : Name) : List Name := Id.run do
  let mut path := [name]
  let mut current := name
  for _ in [0:parent.size] do
    match parent.get? current with
    | some next =>
        if next == current then break
        path := next :: path
        current := next
    | none => break
  return path

/-- What the policy refuses, one line each, with the way to it: each assumption beyond Lean's
three that `proofs` or `others` reach, and each project constant with a defect
(`projectDefect?`) that `proofs` reach. A proof rests on the definitions it reaches, so their
executed code must be the code the kernel checked; a constant no proof reaches (the code of a
derived `Repr` on a nested type, an environment extension) is recorded by `unreachedDefects`. -/
def dependencyProblems (env : Environment) (proofs : Array Name) (others : Array Name := #[]) :
    Array (Name × String) := Id.run do
  let fromProofs := reach env proofs
  let parent := reach env others fromProofs
  let mut problems := #[]
  for (name, _) in parent do
    let some info := env.find? name | continue
    let way := " (" ++ " → ".intercalate ((pathTo parent name).map toString) ++ ")"
    let assumption : Bool := match info with
      | .axiomInfo _ => true
      | _ => false
    if assumption && !allowedAxioms.contains name then
      problems := problems.push (name, s!"{name} is an assumption beyond Lean's three{way}")
    else if fromProofs.contains name && (moduleOf? env name).all (!toolchainModule ·) then
      if let some defect := projectDefect? env name info then
        problems := problems.push (name, s!"{name} {defect}{way}")
  return problems.qsort (·.2 < ·.2)

/-- The constants among `names` with a defect, counted by defect: what the policy accepts
because no proof reaches it. -/
def unreachedDefects (env : Environment) (names : Array Name) : Array (String × Nat) := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for name in names do
    if let some info := env.find? name then
      if let some defect := projectDefect? env name info then
        counts := counts.insert defect (counts.getD defect 0 + 1)
  return counts.toArray.qsort (·.1 < ·.1)

/-- Check a renamed copy of each theorem and definition of the current file among `names` with
the kernel, its checking on: one that was added while checking was off and does not check fails
here. -/
def recheckLocal (names : Array Name) : CoreM Unit := do
  let env ← getEnv
  let options := (← getOptions).setBool `debug.skipKernelTC false
  let mut kernel := env.toKernelEnv
  for name in names do
    unless (moduleOf? env name).isNone do continue
    let copy := `_solcore_recheck ++ name
    let declaration? : Option Declaration := match env.find? name with
      | some (.thmInfo info) => some (.thmDecl { info with name := copy })
      | some (.defnInfo info) =>
          if info.safety == .safe then some (.defnDecl { info with name := copy }) else none
      | _ => none
    if let some declaration := declaration? then
      match Kernel.Environment.addDecl kernel options declaration with
      | .ok next => kernel := next
      | .error error => throwKernelException error

/-- Fail unless each declaration passes the policy: what it reaches (`dependencyProblems`), and
the kernel again for what it reaches in the current file. -/
elab "#solcore_check_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let env ← getEnv
    let problems := dependencyProblems env #[name]
    unless problems.isEmpty do
      throwErrorAt id
        m!"{name} does not pass the proof policy:\n{"\n".intercalate (problems.map (·.2)).toList}"
    let reached := (reach env #[name]).fold (init := #[]) fun names used _ => names.push used
    try liftCoreM <| recheckLocal reached
    catch error =>
      throwErrorAt id m!"{name} reaches a declaration the kernel refuses: {error.toMessageData}"

end Solcore.Prove.Tactic.Test
