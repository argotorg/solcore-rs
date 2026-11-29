import Solcore.Frontend.ProgramInterfaces

/-!
# Std mode's loading: std's integer modules as source, on demand

Std mode loads std's integer modules as Lean's standard library (`.standard`), in place of the
names that `StandardModules.lean` knows them by, so `std` and `std.X` resolve to them first
(`resolveProgramModuleComponents?`), and std's other modules keep their names. Only the
declarations a program reaches are catalogued and checked (`reach`):

- a declaration's references are the names its syntax uses, not the ones it binds: identifiers
  in expressions and patterns, the base and the name of a field or method (`T.m`, `e.f`), the
  names of types, the traits of `where` predicates and implementation heads, and the traits that
  an operator, a compound assignment or an integer literal calls (`Int`, and `uint256`, which an
  open literal defaults to);
- the program's own modules give the first names, those of their selected imports and exports
  among them; a std declaration is reached when it declares
  a reached name (a trait also by one of its methods' names), and then its references are reached;
- an implementation is reached when its trait is and its subject's head type is reached, a type
  parameter or a builtin type; a default implementation when its trait is.

Only the std modules that the program's imports reach load (`reachedModules`), as upstream loads
only these, so a program that imports no std module loads as in the builtin mode. Each std file
keeps its pragmas, its imports and its reached declarations, and its exports less the names whose
declarations were not reached. A std file's own imports and exports are kept and reach nothing, as
they are no declarations. A file whose items nest deeper than the collection's fuel is refused
while loading (`parseWithin`). With no std source the load is `loadProgram`'s
(`loadProgramWith_nil`). What steps aside where std declares a name is std mode's step 2.
-/

set_option autoImplicit false

namespace Solcore.Frontend.StandardReach

open Syntax

/-- The traits a binary operator calls; `&&` and `||` call none. -/
def binaryTraits : BinaryOp → List String
  | .multiply => ["Mul"]
  | .divide => ["Div"]
  | .modulo => ["Mod"]
  | .add => ["Add"]
  | .subtract => ["Sub"]
  | .shiftLeft => ["Shl"]
  | .shiftRight => ["Shr"]
  | .bitAnd => ["BitAnd"]
  | .bitXor => ["BitXor"]
  | .bitOr => ["BitOr"]
  | .less | .greater | .lessEqual | .greaterEqual => ["Ord", "Eq"]
  | .equal | .notEqual => ["Eq"]
  | .logicalAnd | .logicalOr => []
  | .uncheckedAdd => ["UncheckedAdd"]
  | .uncheckedSubtract => ["UncheckedSub"]
  | .uncheckedMultiply => ["UncheckedMul"]
  | .uncheckedDivide => ["UncheckedDiv"]
  | .uncheckedModulo => ["UncheckedMod"]

/-- The traits a unary operator calls: `-e` reads as `0 - e`. -/
def unaryTraits : UnaryOp → List String
  | .logicalNot => []
  | .bitNot => ["BitNot"]
  | .negate => ["Sub"]

/-- The traits a compound assignment calls. -/
def assignTraits : ValueAssignOp → List String
  | .equal => []
  | .add => ["Add"]
  | .subtract => ["Sub"]
  | .multiply => ["Mul"]
  | .divide => ["Div"]
  | .modulo => ["Mod"]
  | .bitAnd => ["BitAnd"]
  | .bitXor => ["BitXor"]
  | .bitOr => ["BitOr"]
  | .shiftLeft => ["Shl"]
  | .shiftRight => ["Shr"]
  | .uncheckedAdd => ["UncheckedAdd"]
  | .uncheckedSubtract => ["UncheckedSub"]
  | .uncheckedMultiply => ["UncheckedMul"]
  | .uncheckedDivide => ["UncheckedDiv"]
  | .uncheckedModulo => ["UncheckedMod"]

/-- An integer literal calls the builtin `Int`, and an open one defaults to `uint256`. -/
def literalNames (literal : CoreLiteral) : List String :=
  match literal.value with
  | .decimal _ | .hexadecimal _ => ["Int", "uint256"]
  | .string _ => []

private def nonempty {α : Type} (list : NonemptyList α) : List α := list.head :: list.tail

/-! The names a syntax tree uses are collected with a fuel for its depth: a top-level item's is
four times its span's bytes and sixteen more (`itemFuel`), which no nesting within the item
reaches. Where it runs out, the collection gives `exhausted`, which is no identifier, and std
mode's load refuses the file (`depthExhausted?`), so the names below cannot be missed silently. -/

/-- What a name collection gives where its fuel runs out: no identifier is spelled so. -/
def exhausted : String := "#depth"

/-- The names a type uses: each component of a named type's path, and its arguments'. -/
def typeNames : Nat → TypeExprValue → List String
  | 0, _ => [exhausted]
  | fuel + 1, .named name arguments =>
      (nonempty name.value.components).map (·.value) ++
        ((arguments.map fun list =>
          (nonempty list.elements).flatMap (typeNames fuel ·.value)).getD [])
  | fuel + 1, .mapping _ _ key value => typeNames fuel key.value ++ typeNames fuel value.value
  | fuel + 1, .proxy _ inner => typeNames fuel inner.value
  | fuel + 1, .function _ parameters returns =>
      parameters.elements.flatMap (typeNames fuel ·.value) ++
        ((returns.map fun list => list.elements.flatMap (typeNames fuel ·.value)).getD [])
  | fuel + 1, .comptime _ _ inner => typeNames fuel inner.value
  | fuel + 1, .tuple elements => elements.flatMap (typeNames fuel ·.value)
  | fuel + 1, .array element _ => typeNames fuel element.value
  | _ + 1, .error => []

private def optionalTypeNames (fuel : Nat) (type : Option TypeExpr) : List String :=
  (type.map (typeNames fuel ·.value)).getD []

def lambdaParameterNames (fuel : Nat) : LambdaParameterValue → List String
  | .inferred _ => []
  | .typed _ _ type => typeNames fuel type.value
  | .error => []

mutual

/-- The names an expression uses. A lambda's parameters are binders. -/
def exprNames : Nat → ExprValue → List String
  | 0, _ => [exhausted]
  | _ + 1, .literal literal => literalNames literal
  | _ + 1, .identifier name => [name.value]
  | fuel + 1, .dotConstructor _ name arguments =>
      name.value ::
        ((arguments.map fun list => list.elements.flatMap (exprNames fuel ·.value)).getD [])
  | fuel + 1, .proxy _ type => typeNames fuel type.value
  | fuel + 1, .lambda _ parameters returnType body =>
      parameters.elements.flatMap (lambdaParameterNames fuel ·.value) ++
        optionalTypeNames fuel returnType ++ blockNames fuel body.value
  | fuel + 1, .unary operator operand => unaryTraits operator.value ++ exprNames fuel operand.value
  | fuel + 1, .binary left operator right =>
      binaryTraits operator.value ++ exprNames fuel left.value ++ exprNames fuel right.value
  | fuel + 1, .index base _ index => exprNames fuel base.value ++ exprNames fuel index.value
  | fuel + 1, .call callee arguments =>
      exprNames fuel callee.value ++ arguments.elements.flatMap (exprNames fuel ·.value)
  | fuel + 1, .field base _ name => exprNames fuel base.value ++ [name.value]
  | fuel + 1, .conditional condition _ thenBranch _ elseBranch =>
      exprNames fuel condition.value ++ exprNames fuel thenBranch.value ++
        exprNames fuel elseBranch.value
  | fuel + 1, .group inner => exprNames fuel inner.value
  | fuel + 1, .tuple elements => elements.elements.flatMap (exprNames fuel ·.value)
  | fuel + 1, .array elements => elements.elements.flatMap (exprNames fuel ·.value)
  | fuel + 1, .newArray _ type length => typeNames fuel type.value ++ exprNames fuel length.value
  | fuel + 1, .slice base _ start _ stop =>
      exprNames fuel base.value ++ ((start.map (exprNames fuel ·.value)).getD []) ++
        ((stop.map (exprNames fuel ·.value)).getD [])
  | _ + 1, .error => []

/-- The names a pattern uses. A bare name may be a constructor written without its payload, so it
counts too. -/
def patternNames : Nat → PatternValue → List String
  | 0, _ => [exhausted]
  | _ + 1, .wildcard _ => []
  | _ + 1, .literal literal => literalNames literal
  | _ + 1, .binder name => [name.value]
  | fuel + 1, .constructor _ qualifiers name arguments =>
      qualifiers.map (·.value) ++ [name.value] ++
        ((arguments.map fun list =>
          (nonempty list.elements).flatMap (patternNames fuel ·.value)).getD [])
  | fuel + 1, .comptime _ expression => exprNames fuel expression.value
  | fuel + 1, .group inner => patternNames fuel inner.value
  | fuel + 1, .tuple elements => elements.elements.flatMap (patternNames fuel ·.value)
  | _ + 1, .error => []

/-- The names a `for` header's item uses. -/
def forItemNames : Nat → ForItemValue → List String
  | 0, _ => [exhausted]
  | fuel + 1, .letDecl _ type initializer =>
      optionalTypeNames fuel type ++ ((initializer.map (exprNames fuel ·.value)).getD [])
  | fuel + 1, .expression expression => exprNames fuel expression.value
  | fuel + 1, .assignValue target operator value =>
      assignTraits operator.value ++ exprNames fuel target.value ++ exprNames fuel value.value
  | fuel + 1, .assignBitNot target _ => "BitNot" :: exprNames fuel target.value

/-- The names a statement uses. A `let`'s name is a binder; inline assembly names none. -/
def statementNames : Nat → StatementValue → List String
  | 0, _ => [exhausted]
  | fuel + 1, .letDecl _ type initializer =>
      optionalTypeNames fuel type ++ ((initializer.map (exprNames fuel ·.value)).getD [])
  | fuel + 1, .returnStmt value => (value.map (exprNames fuel ·.value)).getD []
  | fuel + 1, .expression expression _ => exprNames fuel expression.value
  | fuel + 1, .assignValue target operator value =>
      assignTraits operator.value ++ exprNames fuel target.value ++ exprNames fuel value.value
  | fuel + 1, .assignBitNot target _ => "BitNot" :: exprNames fuel target.value
  | fuel + 1, .matchWith scrutinees arms =>
      (nonempty scrutinees.elements).flatMap (exprNames fuel ·.value) ++
        arms.value.cases.flatMap (fun arm =>
          patternNames fuel arm.value.pattern.value ++ blockNames fuel arm.value.body.value) ++
        ((arms.value.defaultBody.map (blockNames fuel ·.value)).getD [])
  | fuel + 1, .forLoop _ initializer condition post body =>
      initializer.flatMap (forItemNames fuel ·.value) ++ exprNames fuel condition.value ++
        post.flatMap (forItemNames fuel ·.value) ++ blockNames fuel body.value
  | fuel + 1, .whileLoop condition body =>
      exprNames fuel condition.value ++ blockNames fuel body.value
  | fuel + 1, .ifThen condition thenBody elseBody =>
      exprNames fuel condition.value ++ blockNames fuel thenBody.value ++
        ((elseBody.map (blockNames fuel ·.value)).getD [])
  | fuel + 1, .block body => blockNames fuel body
  | _ + 1, .assembly _ | _ + 1, .breakStmt | _ + 1, .continueStmt | _ + 1, .error => []

/-- The names a block's statements use. -/
def blockNames : Nat → List (Located StatementValue) → List String
  | 0, _ => [exhausted]
  | fuel + 1, statements => statements.flatMap (statementNames fuel ·.value)

end

/-- The names a predicate uses: its subject's, its trait and its arguments'. -/
def predicateNames (fuel : Nat) (predicate : Predicate) : List String :=
  typeNames fuel predicate.subject.value ++ [predicate.traitName.value] ++
    ((predicate.arguments.map fun list =>
      (nonempty list.elements).flatMap (typeNames fuel ·.value)).getD [])

def whereNames (fuel : Nat) (clause : Option WhereClause) : List String :=
  (clause.map fun clause => (nonempty clause.predicates).flatMap (predicateNames fuel)).getD []

private def parameterNames (fuel : Nat) (parameter : FunctionParameter) : List String :=
  match parameter.value with
  | .typed _ _ type => typeNames fuel type.value
  | .error => []

/-- The names a function's signature uses: its parameters' and results' types and its `where`. -/
def signatureNames (fuel : Nat) (signature : FunctionSignature) : List String :=
  signature.parameters.elements.flatMap (parameterNames fuel) ++
    ((signature.returnsClause.map fun clause =>
      clause.types.elements.flatMap (typeNames fuel ·.value)).getD []) ++
    whereNames fuel signature.whereClause

def functionNames (fuel : Nat) (declaration : FunctionDeclValue) : List String :=
  signatureNames fuel declaration.signature ++ blockNames fuel declaration.body.value

def enumNames (fuel : Nat) (declaration : EnumDeclValue) : List String :=
  declaration.constructors.flatMap fun constructor =>
    (constructor.value.fields.map fun fields =>
      fields.elements.flatMap (typeNames fuel ·.value)).getD []

/-- A selector's spelling: a name, or an operator's. -/
def selectorName (selector : SelectorName) : String :=
  match selector.value with
  | .identifier name => name.value
  | .operator spelling => spelling

/-- The names an export names: its listed names, and those it takes from another module. -/
def exportNames (declaration : ExportDecl) : List String :=
  let name := fun (name : ExportName) => match name.value with
    | .identifier identifier _ => [identifier.value]
    | _ => []
  match declaration.value with
  | .local items => items.elements.flatMap fun item => match item.value with
    | .name exported => name exported
    | .moduleWildcard _ _ => []
  | .itemsFrom _ selection => match selection.value with
    | .selected names => names.elements.flatMap name
    | .wildcard _ => []
  | _ => []

/-- The names a top-level item's value uses, with `fuel` for its syntax's depth. A selected import
uses the names it selects, and an export the names it exports. -/
def itemReferences (fuel : Nat) : TopItemValue → List String
  | .function declaration => functionNames fuel declaration.value
  | .trait declaration =>
      whereNames fuel declaration.value.whereClause ++
        declaration.value.methods.flatMap (signatureNames fuel ·.value.signature)
  | .impl declaration =>
      declaration.value.traitName.value ::
        ((nonempty declaration.value.headArguments.elements).flatMap (typeNames fuel ·.value) ++
          whereNames fuel declaration.value.whereClause ++
          declaration.value.methods.flatMap (functionNames fuel ·.value.declaration.value))
  | .enum declaration => enumNames fuel declaration.value
  | .typeAlias declaration => typeNames fuel declaration.value.value.value
  | .contract declaration =>
      declaration.value.members.flatMap fun member => match member.value with
        | .field field =>
            typeNames fuel field.value.type.value ++
              ((field.value.initializer.map (exprNames fuel ·.value)).getD [])
        | .function function => functionNames fuel function.value
        | .constructor constructor =>
            constructor.value.parameters.elements.flatMap (parameterNames fuel) ++
              blockNames fuel constructor.value.body.value
        | .fallback fallback => blockNames fuel fallback.value.body.value
        | .typeAlias alias => typeNames fuel alias.value.value.value
        | .enum declaration => enumNames fuel declaration.value
        | .error => []
  | .importDecl declaration => match declaration.value with
    | .selected selection _ _ =>
        (nonempty selection.elements).map fun item => selectorName item.value.source
    | _ => []
  | .exportDecl declaration => exportNames declaration
  | .pragmaDecl _ | .error => []

/-- A top-level item's fuel for its syntax's depth: four times its span's bytes, and sixteen. -/
def itemFuel (item : TopItem) : Nat := 4 * (item.span.endByte - item.span.startByte) + 16

/-- The names a top-level item uses. -/
def references (item : TopItem) : List String := itemReferences (itemFuel item) item.value

/-- The first item of a file whose names cannot be collected within `fuel`, by its span. -/
def depthExhausted? (file : ParsedFile) (fuel : TopItem → Nat := itemFuel) : Option SourceSpan :=
  (file.items.find? fun item => (itemReferences (fuel item) item.value).contains exhausted).map
    (·.span)

/-- The names a top-level item declares: a function's, a type's and its constructors', a trait's
and its methods', a contract's. -/
def declares : TopItemValue → List String
  | .function declaration => [declaration.value.signature.name.value]
  | .trait declaration =>
      declaration.value.name.value :: declaration.value.methods.map (·.value.signature.name.value)
  | .enum declaration =>
      declaration.value.name.value :: declaration.value.constructors.map (·.value.name.value)
  | .typeAlias declaration => [declaration.value.name.value]
  | .contract declaration => [declaration.value.name.value]
  | .impl _ | .importDecl _ | .exportDecl _ | .pragmaDecl _ | .error => []

/-- Types that are reached without a declaration: Lean's builtins. -/
def builtinTypeNames : List String := ["word", "bool", "integer", "address", "bytes", "string"]

/-- The head type of a type, where it is named. -/
def headName? : TypeExprValue → Option String
  | .named name _ => (nonempty name.value.components).getLast?.map (·.value)
  | _ => none

/-- Whether an item is reached by the names `reached`: a declaration by a name it declares, an
implementation by its trait and its subject's head type, a default implementation by its trait. -/
def isReached (reached : Std.HashSet String) : TopItemValue → Bool
  | .impl declaration =>
      reached.contains declaration.value.traitName.value &&
        (declaration.value.defaultMarker.isSome ||
          match headName? declaration.value.headArguments.elements.head.value with
          | none => true
          | some head =>
              reached.contains head || builtinTypeNames.contains head ||
                ((declaration.value.genericParameters.map fun list =>
                  (nonempty list.elements).any (·.value == head)).getD false))
  | item => (declares item).any reached.contains

/-- The std items a program reaches, by file and item index, from the names its own files use. -/
def reach (program standard : List ParsedFile) : List (Nat × Nat) := Id.run do
  let items := standard.zipIdx.flatMap fun (file, fileIndex) =>
    file.items.zipIdx.map fun (item, itemIndex) => ((fileIndex, itemIndex), item)
  let mut reached : Std.HashSet String :=
    Std.HashSet.ofList (program.flatMap fun file => file.items.flatMap references)
  let mut kept : List (Nat × Nat) := []
  for _ in [0:items.length + 1] do
    let fresh := items.filter fun (key, item) => !kept.contains key && isReached reached item.value
    if fresh.isEmpty then break
    for (key, item) in fresh do
      kept := key :: kept
      reached := reached.insertMany (references item ++ declares item.value)
  return kept

/-- An export name less the names whose declarations were not reached. -/
private def exportNameKept (pruned : Std.HashSet String) (name : ExportName) : Bool :=
  match name.value with
  | .identifier identifier _ => !pruned.contains identifier.value
  | _ => true

/-- An export declaration less the names whose declarations were not reached; none where it then
exports nothing. -/
def pruneExport (pruned : Std.HashSet String) (declaration : ExportDecl) : Option ExportDecl :=
  match declaration.value with
  | .local items =>
      let kept := items.elements.filter fun item => match item.value with
        | .name name => exportNameKept pruned name
        | .moduleWildcard _ _ => true
      if kept.isEmpty then none
      else some { declaration with value := .local { items with elements := kept } }
  | .itemsFrom path selection =>
      match selection.value with
      | .selected names =>
          let kept := names.elements.filter (exportNameKept pruned)
          if kept.isEmpty then none
          else some { declaration with
            value := .itemsFrom path
              { selection with value := .selected { names with elements := kept } } }
      | .wildcard _ => some declaration
  | _ => some declaration

/-- The module path an import names, by its components. -/
def importComponents (declaration : ImportDecl) : List String :=
  programModulePathComponents (match declaration.value with
    | .plain path | .namespace path _ | .wildcard path _ | .selected _ path _ => path)

/-- The module path an export takes names from, by its components; none for a local export. -/
def exportComponents? (declaration : ExportDecl) : Option (List String) :=
  match declaration.value with
  | .module path | .moduleAs path _ | .itemsFrom path _ =>
      some ((nonempty path.value.components).map (·.value))
  | .local _ => none

/-- The std module a path names, by its path in the standard library: `std` itself, or `X` for
`std.X`; none for any other module. -/
def standardPath? : List String → Option (List String)
  | ["std"] => some ["std"]
  | "std" :: first :: rest => some (first :: rest)
  | _ => none

/-- A std file's path in the standard library: its source path less its extension, by `/`. -/
def standardFilePath (file : ParsedFile) : List String :=
  ((file.source.path.splitOn ".").head!.splitOn "/")

/-- The std modules that files' imports and exports name. -/
private def namedStandardModules (files : List ParsedFile) : List (List String) :=
  files.flatMap fun file => file.items.filterMap fun item => match item.value with
    | .importDecl declaration => standardPath? (importComponents declaration)
    | .exportDecl declaration => (exportComponents? declaration).bind standardPath?
    | _ => none

/-- The std modules a program reaches: those its own modules import or export from, and those
the reached std modules import or export from in turn, as upstream loads only these. -/
def reachedModules (program standard : List ParsedFile) : List (List String) := Id.run do
  let mut reached := (namedStandardModules program).eraseDups
  for _ in [0:standard.length + 1] do
    let files := standard.filter fun file => reached.contains (standardFilePath file)
    let more := (namedStandardModules files).eraseDups.filter (!reached.contains ·)
    if more.isEmpty then break
    reached := reached ++ more
  return reached

/-- Std's files that the program's imports reach (`reachedModules`), each with its reached
declarations, its pragmas and imports, and its exports less the names that were not reached; a std
module that no import reaches is not loaded. -/
def prune (program standard : List ParsedFile) : List ParsedFile :=
  let modules := reachedModules program standard
  let standard := standard.filter fun file => modules.contains (standardFilePath file)
  let kept := reach program standard
  let keptItems := standard.zipIdx.flatMap fun (file, fileIndex) =>
    file.items.zipIdx.filterMap fun (item, itemIndex) =>
      if kept.contains (fileIndex, itemIndex) then some item.value else none
  let keptNames : Std.HashSet String := Std.HashSet.ofList (keptItems.flatMap declares)
  let pruned : Std.HashSet String := Std.HashSet.ofList
    ((standard.flatMap fun file => file.items.flatMap (declares ·.value)).filter
      (!keptNames.contains ·))
  standard.zipIdx.map fun (file, fileIndex) =>
    { file with items := file.items.zipIdx.filterMap fun (item, itemIndex) =>
        match item.value with
        | .pragmaDecl _ | .importDecl _ => some item
        | .exportDecl declaration =>
            (pruneExport pruned declaration).map fun declaration =>
              { item with value := .exportDecl declaration }
        | _ => if kept.contains (fileIndex, itemIndex) then some item else none }

/-- Parse a workspace file, as the load parses one (`loadValidatedProgram`). -/
def parseFile (file : Workspace.WorkspaceFile) : Except ProgramLoadError Syntax.ParsedFile :=
  let syntaxFile := syntaxSourceFileOfWorkspaceFile file
  match Syntax.Unchecked.prepare syntaxFile with
  | .error error => .error (.uncheckedBlock file.id error)
  | .ok (blanked, blocks) =>
  match Syntax.Parser.parse blanked with
  | .error error => .error (.syntaxInvariant file.id error)
  | .ok output =>
      if output.lexicalDiagnostics.isEmpty && output.parseDiagnostics.isEmpty then
        match pragmaSolcoreProblems output.parsed with
        | [] =>
            (Syntax.Unchecked.mark (4 * syntaxFile.content.utf8ByteSize + 4) blocks
              output.parsed).mapError (.uncheckedBlock file.id)
        | problems => .error (.pragmaSolcore file.id problems)
      else
        .error (.sourceDiagnostics file.id output.lexicalDiagnostics output.parseDiagnostics)

/-- Parse a workspace file, refused where an item's names cannot be collected within its fuel
(`depthExhausted?`), as a syntax tree deeper than its fuel. -/
def parseWithin (file : Workspace.WorkspaceFile) : Except ProgramLoadError Syntax.ParsedFile := do
  let parsed ← parseFile file
  match depthExhausted? parsed with
  | some span => throw (.syntaxInvariant file.id (.parserInvariant (.fuelExhausted .topLevel span)))
  | none => pure parsed

/-- Parse one of std's sources as a module of the standard library. -/
def parseStandard (source : Workspace.RawSourceFile) :
    Except ProgramLoadError Syntax.ParsedFile := do
  let some path := Workspace.CanonicalSourcePath.parse source.path
    | throw (.workspace (.invalidExternalSourcePath "std" source.path))
  parseWithin { id := { library := .standard, path }, content := source.content }

/-- The workspace's parsed files with the builtin `sum`'s module where a workspace file names it, as
the load adds it. -/
def withBuiltinSum (workspace : Workspace.ValidatedUserWorkspace)
    (sources : List Syntax.ParsedFile) :
    List Syntax.ParsedFile :=
  if workspace.files.any (fun file => namesBuiltinSum file.content) then
    match Workspace.CanonicalSourcePath.parse (builtinSumPath ++ ".solc") with
    | some path =>
        match parseFile { id := { library := .standard, path }, content := builtinSumSource } with
        | .ok source => sources ++ [source]
        | .error _ => sources
    | none => sources
  else sources

/-- The load in std mode beside std modules already parsed (`parseStandard`): the workspace as the
load parses it (`loadValidatedProgram`'s steps), beside the std modules as Lean's standard library,
each with the declarations the program reaches (`prune`), and then the imports, checked against
them. A batch of programs parses std once and loads each program so. -/
def loadProgramWithParsed (raw : Workspace.RawWorkspace) (std : List Syntax.ParsedFile) :
    Except (List ProgramLoadError) LoadedProgram := do
  let workspace ← (Workspace.validate raw).mapError (·.map ProgramLoadError.workspace)
  let parsed := workspace.files.map parseWithin
  let errors := parsed.filterMap fun result => match result with
    | .error error => some error
    | .ok _ => none
  unless errors.isEmpty do throw errors
  let own := withBuiltinSum workspace (parsed.filterMap fun result => match result with
    | .ok source => some source
    | .error _ => none)
  let sources := own ++ prune own std
  let environment ←
    (buildProgramEnvironment sources).mapError (·.map ProgramLoadError.environment)
  match programImportErrors environment workspace.entry.toModuleId with
  | [] => pure { workspace, sources, environment }
  | errors => throw [.imports errors]

/-- The load in std mode: std's integer modules `standard` parsed, then the program loaded beside
them (`loadProgramWithParsed`). With no std source it is `loadProgram`. -/
def loadProgramWith (raw : Workspace.RawWorkspace) (standard : List Workspace.RawSourceFile) :
    Except (List ProgramLoadError) LoadedProgram :=
  match standard with
  | [] => loadProgram raw
  | _ => do
      let std ← (standard.mapM parseStandard).mapError ([·])
      loadProgramWithParsed raw std

/-- With no std source, std mode's load is the ordinary one. -/
theorem loadProgramWith_nil (raw : Workspace.RawWorkspace) :
    loadProgramWith raw [] = loadProgram raw := rfl

end Solcore.Frontend.StandardReach
