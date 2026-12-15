import Solcore.Frontend.FullSource.Selection
import Solcore.Frontend.SourceChecks
import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment

/-!
# Whole-program checking in the full-source profile

The checker the source commands run over a loaded program. In order: the full-source profile
with the prelude's traits (`invokable`, `Str`), the program's imports, the written parameter
lists, strict headers and their formation, each implementation's superclasses where it is
declared, every function and implementation method body with the written-source checks before
and after inference, and last the goals that two declared givens reach. Contract members are not
functions of the signature catalog and are not checked here.

Main declarations: `checkProgram`, `checkBody`, `headers`, `Error`.
-/

namespace Solcore.Frontend.FullSourceChecking
open SourceInference SourceChecks

/-- Why one written body is refused. -/
inductive BodyFailure where
  /-- The signature names no declaration of the environment. -/
  | missingDeclaration
  /-- The written-source checks that run on the body as written. -/
  | beforeInference (diagnostics : List Diagnostic)
  | inference (error : SourceInference.Error)
  /-- The written-source checks that read the typed body. -/
  | afterInference (diagnostics : List Diagnostic)
  deriving Repr

/-- Where a full-source program check stops. The header stages stop at their first failing stage;
the body stage reports every refused body. -/
inductive Error where
  | prelude (message : String)
  | imports (errors : List ProgramInterfaceError)
  | parameters (diagnostics : List Diagnostic)
  | signatures (errors : List ProgramSignatureError)
  | formation (errors : List ProgramSignatureFormationError)
  /-- A superclass not provided where its implementation is declared, or a goal that two
  declared givens reach. -/
  | program (errors : List ProgramCheckError)
  | function (name : String) (id : Resolved.DeclarationId) (failure : BodyFailure)
  | method (name : String) (id : ProgramImplMethodId) (failure : BodyFailure)
  deriving Repr

/-- The program's environment in the full-source profile, with the prelude's declarations. -/
def environment (loaded : LoadedProgram) : Except Error ProgramEnvironment :=
  (SourcePrelude.prepareEnvironment (loaded.withSourceProfile .fullSource).environment).mapError
    .prelude

/-- The checked headers of a full-source environment whose entry module is `entry`. `prepare`
adds what a published prefix already holds (its implementations) before superclasses and bodies
are checked; the headers formed here are the program's own. -/
def headers (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (prepare : ProgramSignatures → ProgramSignatures := id) : Except Error ProgramSignatures := do
  let imports := programImportErrors environment entry
  unless imports.isEmpty do throw (.imports imports)
  let parameters := environment.declarations.flatMap fun d => checkDeclarationParameters d.source
  unless parameters.isEmpty do throw (.parameters parameters)
  let own ← (buildSourceProfileSignatures environment).mapError .signatures
  (validateProgramSignatureFormation own).mapError .formation
  let signatures := prepare own
  let superclasses := FullSourceEvidence.superclassErrors environment signatures
  unless superclasses.isEmpty do throw (.program superclasses)
  return signatures

/-- The signature an implementation method's body is checked at: its trait's method, or the
builtin `Int` head's, which has no trait declaration. -/
def methodSignature (signatures : ProgramSignatures) (target : ImplementationMethodCheckTarget) :
    Except Error ProgramFunctionSignature :=
  match signatures.trait? target.method.traitMethod.trait with
  | some trait => .ok (target.implementation.functionSignatureOfMethodWithTrait trait target.method)
  | none =>
    if target.implementation.head.trait == .builtin .int then
      .ok (target.implementation.functionSignatureOfMethod target.method)
    else .error (.signatures [.traitCatalogUnavailable target.implementation.id
      target.method.traitMethod.trait])

/-- One written body: the written-source checks on the body as written, the body through the
prelude's entry (source checks, operators, string literals, callable values), and the
written-source checks on the typed body. -/
def checkBody (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (signature : ProgramFunctionSignature) (fuel : Nat := 1024) :
    Except BodyFailure CheckedFunction := do
  let some declaration := environment.declaration? signature.id | throw .missingDeclaration
  let context := contextFor environment signatures signature declaration
  let tree := actions signature.source
  let before := beforeInference context signature.source tree
  unless before.isEmpty do throw (.beforeInference before)
  let body ← (SourcePrelude.checkFunctionBody environment signatures signature fuel).mapError
    .inference
  let after := afterInference context signature.source tree body.typedBody
  unless after.isEmpty do throw (.afterInference after)
  return body

/-- Check every function and implementation method body against `signatures`, in catalog order.
A method keeps the rule list it was checked with for the native header resolver. -/
def checkBodies (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (fuel : Nat := 1024) :
    Except (List Error) (List CheckedFunction × List CheckedImplementationMethod) := Id.run do
  let mut errors : Array Error := #[]
  let mut functions : Array CheckedFunction := #[]
  for f in signatures.functions do
    match checkBody environment signatures f fuel with
    | .ok body => functions := functions.push body
    | .error failure => errors := errors.push (.function f.name f.id failure)
  let mut methods : Array CheckedImplementationMethod := #[]
  for target in implementationMethodCheckTargets signatures do
    match methodSignature signatures target with
    | .error e => errors := errors.push e
    | .ok f =>
      match checkBody environment signatures f fuel with
      | .ok checked =>
        methods := methods.push {id := target.method.id, checked, headerRules := signatures.resolutionRules}
      | .error failure => errors := errors.push (.method f.name target.method.id failure)
  if errors.isEmpty then return .ok (functions.toList, methods.toList) else return .error errors.toList

/-- Check a loaded program, std and the application together, in the full-source profile. -/
def checkProgram (loaded : LoadedProgram) (prepare : ProgramSignatures → ProgramSignatures := id)
    (fuel : Nat := 1024) : Except (List Error) CheckedProgram := do
  let environment ← (environment loaded).mapError ([·])
  let signatures ← (headers environment loaded.workspace.entry.toModuleId prepare).mapError ([·])
  let (functions, methods) ← checkBodies environment signatures fuel
  let ambiguous := ambiguousGivenErrors signatures functions methods
  unless ambiguous.isEmpty do throw [.program ambiguous]
  return ⟨environment, signatures, functions, methods⟩

end Solcore.Frontend.FullSourceChecking
