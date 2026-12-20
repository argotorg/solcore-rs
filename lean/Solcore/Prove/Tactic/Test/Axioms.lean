import Lean.Elab.Command
import Lean.AddDecl
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.NoncomputableAttr
import Lean.Compiler.LCNF.Util
import Lean.Meta.Constructions.CtorIdx
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns

/-! The proof policy, checked on the elaborated declarations rather than on the source text.

`dependencyProblems env proofs others` follows every constant the roots reach through types and
values, in every module. It reports each assumption reached beyond Lean's three (`propext`,
`Classical.choice`, `Quot.sound`): the placeholder of a missing proof, a declared assumption, and
those that native evaluation brings in, both the two of Lean's reflection and the ones a native
decision generates. From the `proofs` it also reports each constant reached from a module outside
Lean's own toolchain whose executed code may differ from the code the kernel checked or that the
kernel does not check as a definition: one Lean does not mark safe, a definition without a
checked body, an opaque constant, one with an alternative or an external implementation, and one
without executable code. Two kinds that Lean generates are admitted, a `T.ctorIdx` with its
alternative implementation and the `_functional` of a definition by `partial_fixpoint`, each
identified by Lean's own data (`projectDefect?`).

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

/-- `value` under exactly `count` leading binders of functions. -/
def underLambdas : Nat → Expr → Option Expr
  | 0, body => some body
  | count + 1, .lam _ _ body _ => underLambdas count body
  | _ + 1, _ => none

/-- `type` under exactly `count` leading binders of function types. -/
def underForalls : Nat → Expr → Option Expr
  | 0, body => some body
  | count + 1, .forallE _ _ body _ => underForalls count body
  | _ + 1, _ => none

/-- Whether `value` is the value Lean's `mkCtorIdx` gives `T.ctorIdx` for an inductive type `T`
with two or more constructors: under one binder for each parameter and index of `T` and one for
the value `x`, `T.casesOn` applied to them in order, with the alternative of each constructor
giving that constructor's index. -/
def casesOnIndex (env : Environment) (T : InductiveVal) (value : Expr) : Bool :=
  let bound := T.numParams + T.numIndices
  match underLambdas (bound + 1) value with
  | none => false
  | some body =>
      let args := body.getAppArgs
      let levels := Level.one :: T.levelParams.map mkLevelParam
      body.getAppFn == .const (mkCasesOnName T.name) levels &&
      args.size == bound + 2 + T.numCtors &&
      (List.range T.numParams).all (fun i => args[i]! == .bvar (bound - i)) &&
      underLambdas (T.numIndices + 1) args[T.numParams]! == some (mkConst ``Nat) &&
      (List.range T.numIndices).all
        (fun i => args[T.numParams + 1 + i]! == .bvar (T.numIndices - i)) &&
      args[bound + 1]! == .bvar 0 &&
      (List.range T.numCtors).all fun i =>
        match T.ctors[i]?.bind env.find? with
        | some (.ctorInfo constructor) =>
            constructor.cidx == i &&
            underLambdas constructor.numFields args[bound + 2 + i]! == some (mkRawNatLit i)
        | _ => false

/-- Whether `code`, whose type takes `bound` arguments before a value `x` of an inductive type,
is the alternative implementation Lean's `mkCtorIdx` generates: under its binders, `x`'s
constructor tag read by Lean's `getObjTagNat`. -/
def readsTag (bound : Nat) (code : DefinitionVal) : Bool :=
  match underForalls bound code.type, underLambdas (bound + 1) code.value with
  | some (.forallE _ valueType _ _), some body =>
      body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0 &&
      body.appFn!.appArg! == valueType.liftLooseBVars 0 1
  | _, _ => false

/-- Whether `name` is a `T.ctorIdx` that Lean generates for an inductive type `T` with its
alternative implementation `T.ctorIdx._impl` (`Lean.mkCtorIdx`): `T` is an inductive type of the
environment with two or more constructors, not one the runtime represents in its own way; the
recorded alternative is exactly `T.ctorIdx._impl`, which reads the constructor's tag and has no
alternative or external implementation of its own; and the value is the one Lean gives
`T.ctorIdx`. Both values being Lean's, the executed code gives the index the kernel checked. -/
def generatedConstructorIndex (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  let alternative := Name.str name "_impl"
  match isCtorIdxCore? env name, info, env.find? alternative with
  | some T, .defnInfo index, some (.defnInfo code) =>
      Compiler.getImplementedBy? env name == some alternative &&
      2 ≤ T.numCtors && !Compiler.LCNF.isRuntimeBuiltinType T.name &&
      index.levelParams == T.levelParams && code.levelParams == T.levelParams &&
      code.type == index.type && casesOnIndex env T index.value &&
      readsTag (T.numParams + T.numIndices) code &&
      (Compiler.getImplementedBy? env alternative).isNone && !isExtern env alternative
  | _, _, _ => false

/-- The functional of a definition whose value is a fixpoint: the value with its body
`Lean.Order.fix _ _ F _` (or `Lean.Order.lfp_monotone _ _ F _`) replaced by `F`. -/
def fixpointFunctional? : Expr → Option Expr
  | .lam binder type body info => (fixpointFunctional? body).map (.lam binder type · info)
  | body =>
      if body.isAppOfArity ``Lean.Order.fix 4 || body.isAppOfArity ``Lean.Order.lfp_monotone 4
      then some body.appFn!.appArg!
      else none

/-- Whether `name` is the `_functional` that Lean generates for a definition by
`partial_fixpoint` (`Lean.Elab.PartialFixpoint.mkFixEq`): `name` is `P._functional` for an entry
of Lean's record of its module's definitions by `partial_fixpoint`
(`Lean.Elab.PartialFixpoint.eqnInfoExt`) whose fixpoint equation is `P._fix_eq`, and its value is
the functional of the fixpoint that the entry's packed definition `P` is. A constant that is only
named so has no such entry. -/
def generatedFunctional (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  let records : Array (Name × PartialFixpoint.EqnInfo) := match env.getModuleIdxFor? name with
    | some module => PartialFixpoint.eqnInfoExt.getModuleEntries env module
    | none => (PartialFixpoint.eqnInfoExt.getState env).toArray
  records.any fun (_, record) =>
    let named : Bool := match record.fixEq? with
      | some (.str packed "_fix_eq") => name == .str packed "_functional"
      | _ => false
    named && match env.find? record.declNameNonRec, info with
      | some (.defnInfo packed), .defnInfo functional =>
          functional.levelParams == packed.levelParams &&
          fixpointFunctional? packed.value == some functional.value
      | _, _ => false

/-- Why a constant outside Lean's toolchain may not stand under a checked proof, if it may not.
A constant with an alternative implementation is refused, except the `T.ctorIdx` Lean generates
for an inductive type `T`, whose alternative reads the constructor's tag
(`generatedConstructorIndex`). A constant without executable code is refused, except the
`_functional` Lean generates for a definition by `partial_fixpoint` (`generatedFunctional`). -/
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
  else if (Compiler.getImplementedBy? env name).isSome &&
      !generatedConstructorIndex env name info then
    some "has an alternative implementation"
  else if isExtern env name then some "has an external implementation"
  else if isNoncomputable env name && !generatedFunctional env name info then
    some "has no executable code"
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
