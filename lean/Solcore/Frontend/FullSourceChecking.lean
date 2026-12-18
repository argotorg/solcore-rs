import Solcore.Frontend.FullSource.Derived
import Solcore.Frontend.FullSource.Selection
import Solcore.Frontend.SourceChecks
import Solcore.Frontend.SourceChecks.Bindings
import Solcore.Frontend.SourcePrelude.Check
import Solcore.Frontend.SourcePrelude.Environment

/-!
# Whole-program checking in the full-source profile

The checker the source commands run over a loaded program. In order: the full-source profile
with the prelude's traits (`invokable`, `Str`), the program's imports, the declarations and
export lists as written (`SourceChecks.declarations`), strict headers and their formation, the
declarations each module derives (`FullSource.Derived`: dispatch name types and `Generic`
implementations) after them, each implementation's superclasses where it is declared; then,
reported together, the names each contract's generated code spells
(`SourceChecks.GeneratedNames`), every function and implementation method body with the
written-source checks before and after inference, and each contract's members. A goal that two
declared givens reach, directly or through their superclasses, takes the first one's proof, as the
compiler's solver does: a coherent program gives each the same dictionary. The function and
implementation method bodies read each module's import visibility from one table, built once per
check after the derived declarations: every module's for a whole program (`ImportTable.build`),
the project's own for a project after std (`importsOf`). A contract's members are checked in the
contract's scope, another environment, and build a module's visibility where they read it.

A contract's members are checked in the contract's scope (`Prepared.Contract.surface`), a delta
over the program's environment, against its catalog (`Prepared.Contract.Surface.catalog`): the
program's without the declarations the contract hides, with its added ones' signatures appended.
A member runs the same three stages
as a function: the written-source checks on the member as written, the contract surface's
inference of its lowered head, and the written-source checks on the typed body. A generated member
(a field reference, the argument copier, the deployment) has no written declaration and runs only
inference.

std can be checked once on its own (`checkEnvironment`) and a project after it (`checkProject`):
the project's modules follow std's, and only the project's headers are formed and only its bodies
and contracts checked. The declarations as written are checked by the same checks over the whole
program on both routes.

Main declarations: `checkProgram`, `checkEnvironment`, `checkProject`, `CheckedPart`,
`CheckedContract`, `checkBody`, `checkContracts`, `headers`, `appendedHeaders`, `Error`,
`Error.diagnostics`, `report`.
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
  /-- A contract member's inference, as the contract's surface reports it: at the use site it
  names where it can. -/
  | contract (error : Prepared.Contract.Error)
  deriving Repr

/-- Where a full-source program check stops. The header stages stop at their first failing stage;
the body stage reports every refused body. -/
inductive Error where
  | prelude (message : String)
  | imports (errors : List ProgramInterfaceError)
  /-- The checks of the declarations and export lists as written (`SourceChecks.declarations`):
  parameter lists, names written twice, fields of `comptime` type, data types that contain
  themselves. -/
  | parameters (diagnostics : List Diagnostic)
  | derivedOverlap (errors : List ProgramSignatureError) (diagnostics : List Diagnostic)
  | signatures (errors : List ProgramSignatureError)
  | formation (errors : List ProgramSignatureFormationError)
  /-- A superclass not provided where its implementation is declared. -/
  | program (errors : List ProgramCheckError)
  /-- A module could not be prepared with its dispatch adapters, or the declarations it derives
  could not be formed. -/
  | derive (module : Workspace.ModuleId) (error : FullSource.Derived.Error)
  | function (name : String) (id : Resolved.DeclarationId) (failure : BodyFailure)
  | method (name : String) (id : ProgramImplMethodId) (failure : BodyFailure)
  /-- A contract's scope or its catalog. -/
  | contract (name : String) (id : Resolved.DeclarationId) (error : Prepared.Contract.Error)
  /-- A member of the contract `contract`, by its path in the module (`C.transfer`). -/
  | member (contract name : String) (id : Resolved.DeclarationId) (failure : BodyFailure)
  /-- Names a contract's generated code spells that resolve to a definition other than std's
  (`SourceChecks.GeneratedNames.program`). -/
  | generatedNames (diagnostics : List Diagnostic)
  /-- Two public methods of the contract `contract` whose selectors collide (`selectorCollisions`). -/
  | selectors (contract : String) (diagnostics : List Diagnostic)
  deriving Repr

/-- Diagnostics carried by interface errors, also available to a workspace load. -/
def importDiagnostics (errors : List ProgramInterfaceError) : List Diagnostic :=
  errors.filterMap fun e => match e with
    | .importQualifierConflict _ name site binding =>
      some ⟨"SC0121", site, s!"conflicting unqualified name `{name}`", some binding, []⟩
    | .itemNamedLikeChild _ name child site path =>
      some ⟨"SC0128", site, s!"`{name}` is named like the loaded module `{child.path.render}`", path, []⟩
    | _ => none

/-- The coded diagnostics an error carries: the declarations' checks, the generated names' check,
and the written-source checks of a body or a member. -/
def Error.diagnostics : Error → List Diagnostic
  | .member _ _ _ (.contract (.dispatch _ (.unsupportedABI _ span reason))) =>
    [⟨"SC0231", span, reason, none, []⟩]
  | .program errors => errors.filterMap fun error => match error with
    | .missingSuperclassInstance _ _ (.undecided _ _ _ site) =>
      some ⟨"SC0248", site, "the superclass implementation depends on how the type parameters " ++
        "are instantiated. Require the competing default's conditions or the superclass itself", none, []⟩
    | _ => none
  | .imports es => importDiagnostics es
  | .derivedOverlap _ ds => ds
  | .parameters ds | .generatedNames ds | .selectors _ ds => ds
  | .function _ _ (.beforeInference ds) | .function _ _ (.afterInference ds)
  | .method _ _ (.beforeInference ds) | .method _ _ (.afterInference ds)
  | .member _ _ _ (.beforeInference ds) | .member _ _ _ (.afterInference ds) => ds
  | _ => []

/-- A coded diagnostic as `code path:line:column: message`, its line and column counted in bytes
in the source it points into, among `sources`. -/
def located (sources : List Workspace.RawSourceFile) (d : Diagnostic) : String :=
  let path := d.span.source.path
  let bytes := ((sources.find? (·.path == path)).map (·.content.toUTF8.toList)).getD []
  let before := bytes.take d.span.startByte
  let line := (before.filter (· == 10)).length + 1
  let column := (before.reverse.takeWhile (· != 10)).length + 1
  s!"{d.code} {path}:{line}:{column}: {d.message}"

/-- A refusal as the project command reports it: each coded diagnostic located in `sources`, and
each error without a code as it is. -/
def report (sources : List Workspace.RawSourceFile) (errors : List Error) : String :=
  String.intercalate "\n" <| errors.flatMap fun e => match e.diagnostics with
    | [] => [reprStr e]
    | ds => ds.map (located sources)

/-- The program's environment in the full-source profile, with the prelude's declarations. -/
def environment (loaded : LoadedProgram) : Except Error ProgramEnvironment :=
  (SourcePrelude.prepareEnvironment (loaded.withSourceProfile .fullSource).environment).mapError
    .prelude

/-- Retain the original errors and report the written sites of derived overlaps. -/
private def signatureFailure (environment : ProgramEnvironment) (errors : List ProgramSignatureError) :
    Error :=
  let ds := errors.filterMap (SourceChecks.signatureDiagnostic environment)
  if ds.any (·.code == "SC0218") then .derivedOverlap errors ds else .signatures errors

/-- The header stages over `written`, the checks of the declarations as written, and the
signatures `form` gives with the rest of the catalog: the program's imports, `written`, the
catalog's formation, `prepare`, and each implementation's superclasses where it is declared. -/
private def headersOf (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (written : Unit → List Diagnostic)
    (form : Unit → Except (List ProgramSignatureError) ProgramSignatures)
    (prepare : ProgramSignatures → ProgramSignatures := id) : Except Error ProgramSignatures := do
  let imports := programImportErrors environment entry
  unless imports.isEmpty do throw (.imports imports)
  let parameters := written ()
  unless parameters.isEmpty do throw (.parameters parameters)
  let own ← (form ()).mapError (signatureFailure environment)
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
  headersOf environment entry (fun _ => SourceChecks.declarations environment)
    (fun _ => buildSourceProfileSignatures environment) prepare

/-- The checked headers of a full-source environment whose catalog begins with `catalog`, the
strict headers of the declarations before `declarations`: only `declarations`' signatures are
formed (`appendSourceProfileSignatures`). The declarations as written are checked by the whole
program's checks over all of `environment` (`SourceChecks.declarations`), as `headers` checks
them, so the two refuse the same declarations. -/
def appendedHeaders (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (catalog : ProgramSignatures) (declarations : List ProgramDeclaration) :
    Except Error ProgramSignatures :=
  headersOf environment entry (fun _ => SourceChecks.declarations environment)
    (fun _ => appendSourceProfileSignatures environment catalog declarations)

/-- `signatures`, the strict headers of `environment`, followed by the declarations `modules`
derive (`FullSource.Derived.derived`): the environment with them appended, its catalog with their
signatures appended, and the derived declarations. The catalog's formation and the
implementations' superclasses are checked again with them. -/
def withDerived (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (modules : List ProgramModule) :
    Except Error (ProgramEnvironment × ProgramSignatures × List ProgramDeclaration) := do
  let mut found := #[]
  for module in modules do
    found := found ++ (← (FullSource.Derived.derived environment signatures module).mapError
      (.derive module.id)).toArray
  if found.isEmpty then return (environment, signatures, [])
  let derived := found.toList
  let environment := { environment with declarations := environment.declarations ++ derived }
  let signatures ← (appendSourceProfileSignatures environment signatures derived).mapError
    (signatureFailure environment)
  (validateProgramSignatureFormation signatures).mapError .formation
  let superclasses := FullSourceEvidence.superclassErrors environment signatures
  unless superclasses.isEmpty do throw (.program superclasses)
  return (environment, signatures, derived)

/-- The derived `Generic` implementations of a checked program, each with the path the compiler
names it by in its module: its data type's name, then `impl#Generic`. A derived declaration's
index is past its module's written items (`derivedDeclaration`), and its trait is `Generic`; a
module derives implementations of other traits too. -/
def derivedGenericPaths (environment : ProgramEnvironment) (signatures : ProgramSignatures) :
    List (Resolved.DeclarationId × List String) :=
  signatures.implementations.filterMap fun impl => do
    guard (derivedDeclaration environment impl.id)
    let .declaration trait := impl.head.trait | none
    guard (trait.moduleId.library == .standard && trait.moduleId.path.render == "Generic" &&
      (signatures.traits.find? (·.id == trait)).any (·.name == "Generic"))
    let rec head : TypeSystem.Ty → Option Resolved.DeclarationId
      | .application f _ => head f
      | .constructor (.declaration id) => some id
      | _ => none
    let data ← head impl.head.subject
    let d ← signatures.dataTypes.find? (·.id == data)
    return (impl.id, [d.name, "impl#Generic"])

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
written-source checks on the typed body. Both read the modules' import visibility from
`imports`. -/
def checkBody (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (signature : ProgramFunctionSignature) (fuel : Nat := 1024) (imports : ImportTable := {})
    (importsSound : ImportTable.Sound environment imports := by exact ImportTable.sound_empty) :
    Except BodyFailure CheckedFunction := do
  let some declaration := environment.declaration? signature.id | throw .missingDeclaration
  let context := { contextFor environment signatures signature declaration with
    imports, importsSound }
  let tree := actions signature.source
  let before := beforeInference context signature.source tree
  unless before.isEmpty do throw (.beforeInference before)
  let body ← (SourcePrelude.checkFunctionBody environment signatures signature fuel
    (imports := imports) (importsSound := importsSound)).mapError fun
      | .nonStandardMapping span => BodyFailure.afterInference [WholeMapping.indexDiagnostic span]
      | e => .inference e
  let after := afterInference context signature.source tree body.typedBody
  unless after.isEmpty do throw (.afterInference after)
  return body

/-- Check the bodies of `functions` and of the methods of `implementations`, all of them in
`signatures`, against `signatures`, in catalog order. A method keeps the rule list it was checked
with for the native header resolver. Every body reads the modules' import visibility from
`imports`. -/
def checkBodiesOf (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (functions : List ProgramFunctionSignature)
    (implementations : List ProgramImplementationSignature) (fuel : Nat := 1024)
    (imports : ImportTable := {})
    (importsSound : ImportTable.Sound environment imports := by exact ImportTable.sound_empty) :
    Except (List Error) (List CheckedFunction × List CheckedImplementationMethod) := Id.run do
  let mut errors : Array Error := #[]
  let mut checkedFunctions : Array CheckedFunction := #[]
  for f in functions do
    match checkBody environment signatures f fuel imports importsSound with
    | .ok body => checkedFunctions := checkedFunctions.push body
    | .error failure => errors := errors.push (.function f.name f.id failure)
  let mut methods : Array CheckedImplementationMethod := #[]
  for target in implementationMethodCheckTargets
      { signatures with implementations := implementations } do
    match methodSignature signatures target with
    | .error e => errors := errors.push e
    | .ok f =>
      match checkBody environment signatures f fuel imports importsSound with
      | .ok checked =>
        methods := methods.push {id := target.method.id, checked, headerRules := signatures.resolutionRules}
      | .error failure => errors := errors.push (.method f.name target.method.id failure)
  if errors.isEmpty then return .ok (checkedFunctions.toList, methods.toList)
  else return .error errors.toList

/-- The import visibility of `modules`, each built once in `environment`. Another module's is
built where a body reads it (`ImportTable.lookup`). -/
def importsOf (environment : ProgramEnvironment) (modules : List ProgramModule) : ImportTable :=
  ⟨modules.map fun module => (module.id, buildProgramImports environment module.id)⟩

theorem importsOf_sound (environment : ProgramEnvironment) (modules : List ProgramModule) :
    ImportTable.Sound environment (importsOf environment modules) := by
  intro entry member
  rcases List.mem_map.mp member with ⟨module, _, rfl⟩
  rfl

/-- Check every function and implementation method body against `signatures`, in catalog order,
with the import visibility of every module of `environment` built once
(`ImportTable.build`). -/
def checkBodies (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (fuel : Nat := 1024) :
    Except (List Error) (List CheckedFunction × List CheckedImplementationMethod) :=
  checkBodiesOf environment signatures signatures.functions signatures.implementations fuel
    (ImportTable.build environment) (ImportTable.sound_build environment)

/-- A contract's checked members, with the contract's scope as a delta over the program's
environment: `hidden` removed and `added` appended (`Prepared.Contract.Surface.over`). -/
structure CheckedContract where
  id : Resolved.DeclarationId
  name : String
  hidden : List Resolved.DeclarationId
  added : List ProgramDeclaration
  members : List Prepared.Contract.CheckedMember
  deriving Repr

/-- One member in its contract's scope, against the contract's catalog: the written-source checks
on the member as written, with the contract's fields as roots; the surface's inference of the
lowered head; the written-source checks on the typed body. -/
def checkContractMember (c : Prepared.Contract.Surface) (signatures : ProgramSignatures)
    (member : Prepared.Contract.Member) (fuel : Nat := 1024) :
    Except BodyFailure Prepared.Contract.CheckedMember := do
  let some declaration := c.environment.declaration? member.id | throw .missingDeclaration
  let some signature := signatures.functions.find? (·.id == member.id)
    | throw .missingDeclaration
  let context := contextFor c.environment signatures signature declaration
  if let some written := member.written then
    let before := beforeInference context written (actions written) c.fieldRoots
    unless before.isEmpty do throw (.beforeInference before)
  let checked ← (c.checkMember signatures member fuel).mapError fun
    | .inference _ (.nonStandardMapping span) =>
      BodyFailure.afterInference [WholeMapping.indexDiagnostic span]
    | e => .contract e
  if let some written := member.written then
    let after := afterInference context written (actions written) checked.checked.typedBody
    unless after.isEmpty do throw (.afterInference after)
  return checked

/-- The compiler's `SC0235`: a public method whose selector an earlier public method of the
contract uses, at the later method and related to the earlier, as the dispatch surface
(`Prepared.Dispatch.surface`) finds it. The surface stops at the first method whose ABI it cannot
write without the derived ABI plans, which it is not given here, so a collision after such a method
is not found; nothing else the surface refuses is reported. -/
def selectorCollisions (prepared : Prepared.Module) (environment : ProgramEnvironment)
    (contract : Syntax.ContractDecl) (key : Prepared.Key) : List Diagnostic :=
  let method (signature : String) : Option Syntax.SourceSpan :=
    let name := (signature.splitOn "(").headD ""
    contract.value.members.findSome? fun member => match member.value with
      | .function f => if f.value.signature.name.value == name then some f.span else none
      | _ => none
  match Prepared.Dispatch.Bindings.native prepared (fun _ => environment) key with
  | .error _ => []
  | .ok bindings => match Prepared.Dispatch.surface prepared bindings key with
    | .error (.selectorCollision selector first second) =>
      match method second with
      | some span =>
        let message := s!"public ABI selector collision in contract \
          `{contract.value.name.value}`: `{first}` and `{second}` both use {selector}"
        [{ code := "SC0235", span := span, related := method first, message := message }]
      | none => []
    | _ => []

/-- Check the members of every contract of `modules`, in module and declaration order, against
`signatures`, the program's catalog over `environment`. Each module is prepared with its contracts'
dispatch adapters (`Prepared.Dispatch.withAdapters`), as `FullSource.Derived` prepares it. A
contract's catalog is `Prepared.Contract.Surface.catalog`. Every refused member is reported, and
the contract's selector collisions (`selectorCollisions`). -/
def checkContracts (environment : ProgramEnvironment) (signatures : ProgramSignatures)
    (modules : List ProgramModule) (fuel : Nat := 1024) :
    Except (List Error) (List CheckedContract) := Id.run do
  let mut errors : Array Error := #[]
  let mut contracts : Array CheckedContract := #[]
  for module in modules do
    unless module.source.items.any (fun item => match item.value with
      | .contract _ => true
      | _ => false) do continue
    let prepared : Except FullSource.Derived.Error Prepared.Module := do
      let prepared ← (Prepared.prepareModule module).mapError .preparation
      (Prepared.Dispatch.withAdapters prepared environment).mapError .adapters
    match prepared with
    | .error e => errors := errors.push (.derive module.id e)
    | .ok prepared =>
      for d in prepared.declarations do
        let .contract source _ := d.head | continue
        let name := source.value.name.value
        let some id := prepared.declarationId? d.origin.key | continue
        let scope : Except Prepared.Contract.Error _ := do
          let c ← Prepared.Contract.surface prepared environment d.origin.key
          return (c, ← (c.catalog signatures).mapError .headers)
        match scope with
        | .error e => errors := errors.push (.contract name id e)
        | .ok (c, catalog) =>
          let collisions := selectorCollisions prepared environment source d.origin.key
          unless collisions.isEmpty do errors := errors.push (.selectors name collisions)
          let mut members := #[]
          for member in c.members do
            match checkContractMember c catalog member fuel with
            | .ok checked => members := members.push checked
            | .error failure =>
              errors := errors.push (.member name (".".intercalate member.path) member.id failure)
          contracts := contracts.push ⟨id, name, c.hidden, c.added, members.toList⟩
  if errors.isEmpty then return .ok contracts.toList
  else return .error errors.toList

private def errorsOf {α : Type} : Except (List Error) α → List Error
  | .error errors => errors
  | .ok _ => []

/-- `SC0239` for the contracts of `modules` (`SourceChecks.GeneratedNames.check`), as one error
or none: reported with the bodies' and members' refusals. -/
def generatedNameErrors (environment : ProgramEnvironment) (modules : List ProgramModule) :
    List Error :=
  let diagnostics := environment.declarations.flatMap fun d =>
    if modules.any (·.id == d.id.moduleId) then
      match d.source.value with
      | .contract c => SourceChecks.GeneratedNames.check environment d.id.moduleId c
      | _ => []
    else []
  if diagnostics.isEmpty then [] else [.generatedNames diagnostics]

/-- Check a whole program in the full-source profile, its contracts' members included:
`environment` holds every module, and `entry` is the module the program is entered at. The
prelude's declarations are added first. -/
def checkEnvironmentWithContracts (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (prepare : ProgramSignatures → ProgramSignatures := id) (fuel : Nat := 1024) :
    Except (List Error) (CheckedProgram × List CheckedContract) := do
  let environment ← (SourcePrelude.prepareEnvironment
    { environment with profile := .fullSource, sourceEntry? := some entry }).mapError
    fun message => [.prelude message]
  let signatures ← (headers environment entry prepare).mapError ([·])
  let generated := generatedNameErrors environment environment.modules
  let (environment, signatures, _) ←
    (withDerived environment signatures environment.modules).mapError ([·])
  let bodies := checkBodies environment signatures fuel
  let contracts := checkContracts environment signatures environment.modules fuel
  let ((functions, methods), contracts) ← match generated, bodies, contracts with
    | [], .ok bodies, .ok contracts => pure (bodies, contracts)
    | generated, bodies, contracts => throw (generated ++ errorsOf bodies ++ errorsOf contracts)
  return (⟨environment, signatures, functions, methods⟩, contracts)

/-- `checkEnvironmentWithContracts` without the checked members. -/
def checkEnvironment (environment : ProgramEnvironment) (entry : Workspace.ModuleId)
    (prepare : ProgramSignatures → ProgramSignatures := id) (fuel : Nat := 1024) :
    Except (List Error) CheckedProgram :=
  (·.1) <$> checkEnvironmentWithContracts environment entry prepare fuel

/-- Check a loaded program, std and the application together, in the full-source profile. -/
def checkProgram (loaded : LoadedProgram) (prepare : ProgramSignatures → ProgramSignatures := id)
    (fuel : Nat := 1024) : Except (List Error) CheckedProgram :=
  checkEnvironment loaded.environment loaded.workspace.entry.toModuleId prepare fuel

/-- What a project adds to a checked std: its modules, its written declarations and those it
derives, the part of each signature list after std's, its checked bodies and contracts, and the
sources it was read from. `CheckedPart.extend` puts it after std's checked program. -/
structure CheckedPart where
  entry : Workspace.ModuleId
  modules : List ProgramModule
  declarations : List ProgramDeclaration
  signatures : ProgramSignatures
  functions : List CheckedFunction
  methods : List CheckedImplementationMethod
  contracts : List CheckedContract := []
  /-- The bytes the project's modules were parsed from, as the caller read them. -/
  sources : List Workspace.RawSourceFile := []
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
formed, after std's (`appendedHeaders`), followed by what the project's modules derive; the
declarations as written are checked over the whole program, as `checkEnvironment` checks them.
Only the project's bodies and contracts are checked: std's bodies keep the meaning they were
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
  let signatures ← (appendedHeaders environment entry before project.declarations).mapError
    ([·])
  let generated := generatedNameErrors environment project.modules
  let (environment, signatures, derived) ←
    (withDerived environment signatures project.modules).mapError ([·])
  let own : ProgramSignatures := {
    functions := signatures.functions.drop before.functions.length
    implRules := signatures.implRules.drop before.implRules.length
    traits := signatures.traits.drop before.traits.length
    implementations := signatures.implementations.drop before.implementations.length
    dataTypes := signatures.dataTypes.drop before.dataTypes.length
    contracts := signatures.contracts.drop before.contracts.length }
  let bodies := checkBodiesOf environment signatures own.functions own.implementations fuel
    (importsOf environment project.modules) (importsOf_sound environment project.modules)
  let contracts := checkContracts environment signatures project.modules fuel
  let ((functions, methods), contracts) ← match generated, bodies, contracts with
    | [], .ok bodies, .ok contracts => pure (bodies, contracts)
    | generated, bodies, contracts => throw (generated ++ errorsOf bodies ++ errorsOf contracts)
  return { part with
    declarations := project.declarations ++ derived
    signatures := own
    functions := functions
    methods := methods
    contracts := contracts }

end Solcore.Frontend.FullSourceChecking
