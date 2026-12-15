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

std can be checked once on its own (`checkEnvironment`) and a project after it (`checkProject`):
the project's modules follow std's, and only the project's headers are formed and only its bodies
checked.

Main declarations: `checkProgram`, `checkEnvironment`, `checkProject`, `CheckedPart`, `checkBody`,
`headers`, `appendedHeaders`, `Error`.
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

/-- The header stages over `declarations`, whose signatures `form` gives with the rest of the
catalog: the program's imports, those declarations' written parameter lists, the catalog's
formation, `prepare`, and each implementation's superclasses where it is declared. -/
private def headersOf (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (declarations : List ProgramDeclaration)
    (form : Unit → Except (List ProgramSignatureError) ProgramSignatures)
    (prepare : ProgramSignatures → ProgramSignatures := id) : Except Error ProgramSignatures := do
  let imports := programImportErrors environment entry
  unless imports.isEmpty do throw (.imports imports)
  let parameters := declarations.flatMap fun d => checkDeclarationParameters d.source
  unless parameters.isEmpty do throw (.parameters parameters)
  let own ← (form ()).mapError .signatures
  (validateProgramSignatureFormation own).mapError .formation
  let signatures := prepare own
  let superclasses := FullSourceEvidence.superclassErrors environment signatures
  unless superclasses.isEmpty do throw (.program superclasses)
  return signatures

/-- The checked headers of a full-source environment whose entry module is `entry`. `prepare`
adds what a published prefix already holds (its implementations) before superclasses and bodies
are checked; the headers formed here are the program's own. -/
def headers (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (prepare : ProgramSignatures → ProgramSignatures := id) : Except Error ProgramSignatures :=
  headersOf environment entry environment.declarations
    (fun _ => buildSourceProfileSignatures environment) prepare

/-- The checked headers of a full-source environment whose catalog begins with `catalog`, the
strict headers of the declarations before `declarations`: only `declarations`' signatures are
formed (`appendSourceProfileSignatures`), and only their parameter lists are checked. -/
def appendedHeaders (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (catalog : ProgramSignatures) (declarations : List ProgramDeclaration) :
    Except Error ProgramSignatures :=
  headersOf environment entry declarations
    (fun _ => appendSourceProfileSignatures environment catalog declarations)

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

/-- Check the bodies of `functions` and of the methods of `implementations`, all of them in
`signatures`, against `signatures`, in catalog order. A method keeps the rule list it was checked
with for the native header resolver. -/
def checkBodiesOf (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (functions : List ProgramFunctionSignature)
    (implementations : List ProgramImplementationSignature) (fuel : Nat := 1024) :
    Except (List Error) (List CheckedFunction × List CheckedImplementationMethod) := Id.run do
  let mut errors : Array Error := #[]
  let mut checkedFunctions : Array CheckedFunction := #[]
  for f in functions do
    match checkBody environment signatures f fuel with
    | .ok body => checkedFunctions := checkedFunctions.push body
    | .error failure => errors := errors.push (.function f.name f.id failure)
  let mut methods : Array CheckedImplementationMethod := #[]
  for target in implementationMethodCheckTargets
      { signatures with implementations := implementations } do
    match methodSignature signatures target with
    | .error e => errors := errors.push e
    | .ok f =>
      match checkBody environment signatures f fuel with
      | .ok checked =>
        methods := methods.push {id := target.method.id, checked, headerRules := signatures.resolutionRules}
      | .error failure => errors := errors.push (.method f.name target.method.id failure)
  if errors.isEmpty then return .ok (checkedFunctions.toList, methods.toList)
  else return .error errors.toList

/-- Check every function and implementation method body against `signatures`, in catalog order. -/
def checkBodies (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (fuel : Nat := 1024) :
    Except (List Error) (List CheckedFunction × List CheckedImplementationMethod) :=
  checkBodiesOf environment signatures signatures.functions signatures.implementations fuel

/-- Check a whole program in the full-source profile: `environment` holds every module, and
`entry` is the module the program is entered at. The prelude's declarations are added first. -/
def checkEnvironment (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (prepare : ProgramSignatures → ProgramSignatures := id) (fuel : Nat := 1024) :
    Except (List Error) CheckedProgram := do
  let environment ← (SourcePrelude.prepareEnvironment
    { environment with profile := .fullSource, sourceEntry? := some entry }).mapError
    fun message => [.prelude message]
  let signatures ← (headers environment entry prepare).mapError ([·])
  let (functions, methods) ← checkBodies environment signatures fuel
  let ambiguous := ambiguousGivenErrors signatures functions methods
  unless ambiguous.isEmpty do throw [.program ambiguous]
  return ⟨environment, signatures, functions, methods⟩

/-- Check a loaded program, std and the application together, in the full-source profile. -/
def checkProgram (loaded : LoadedProgram) (prepare : ProgramSignatures → ProgramSignatures := id)
    (fuel : Nat := 1024) : Except (List Error) CheckedProgram :=
  checkEnvironment loaded.environment loaded.workspace.entry.toModuleId prepare fuel

/-- What a project adds to a checked std: its modules and declarations, the part of each
signature list after std's, and its checked bodies. `CheckedPart.extend` puts it after std's
checked program. -/
structure CheckedPart where
  entry : Workspace.ModuleId
  modules : List ProgramModule
  declarations : List ProgramDeclaration
  signatures : ProgramSignatures
  functions : List CheckedFunction
  methods : List CheckedImplementationMethod
  deriving Repr

private def appendSignatures (first second : ProgramSignatures) : ProgramSignatures :=
  { functions := first.functions ++ second.functions
    implRules := first.implRules ++ second.implRules
    traits := first.traits ++ second.traits
    implementations := first.implementations ++ second.implementations
    dataTypes := first.dataTypes ++ second.dataTypes
    contracts := first.contracts ++ second.contracts }

/-- std's environment with the project's modules and declarations after std's, entered at the
project's entry. -/
def CheckedPart.environment (std : ProgramEnvironment) (part : CheckedPart) : ProgramEnvironment :=
  { std with
    modules := std.modules ++ part.modules
    declarations := std.declarations ++ part.declarations
    sourceEntry? := some part.entry }

/-- The whole checked program: std's, then the project's part. -/
def CheckedPart.extend (std : CheckedProgram) (part : CheckedPart) : CheckedProgram :=
  ⟨part.environment std.environment, appendSignatures std.signatures part.signatures,
    std.functions ++ part.functions, std.methods ++ part.methods⟩

/-- Check a project after a std checked alone (`checkEnvironment`). `project` holds only the
project's modules and declarations; std's come from `std`, first. Only the project's headers are
formed, after std's (`appendedHeaders`). Only the project's bodies are checked, and only they
are checked for goals that two declared givens reach: std's bodies keep the meaning they were
checked with, against std's catalog. -/
def checkProject (std : CheckedProgram) (project : ProgramEnvironment)
    (entry : Workspace.ModuleId) (fuel : Nat := 1024) : Except (List Error) CheckedPart := do
  let part : CheckedPart := {
    entry := entry
    modules := project.modules
    declarations := project.declarations
    signatures := { functions := [], implRules := [], traits := [], implementations := [] }
    functions := []
    methods := [] }
  let environment := part.environment std.environment
  let before := std.signatures
  let signatures ← (appendedHeaders environment entry before project.declarations).mapError ([·])
  let own : ProgramSignatures := {
    functions := signatures.functions.drop before.functions.length
    implRules := signatures.implRules.drop before.implRules.length
    traits := signatures.traits.drop before.traits.length
    implementations := signatures.implementations.drop before.implementations.length
    dataTypes := signatures.dataTypes.drop before.dataTypes.length
    contracts := signatures.contracts.drop before.contracts.length }
  let (functions, methods) ←
    checkBodiesOf environment signatures own.functions own.implementations fuel
  let ambiguous := ambiguousGivenErrors signatures functions methods
  unless ambiguous.isEmpty do throw [.program ambiguous]
  return { part with signatures := own, functions := functions, methods := methods }

end Solcore.Frontend.FullSourceChecking
