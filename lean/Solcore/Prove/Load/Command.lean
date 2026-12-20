import Lean
import Solcore.Prove.Load.Digest
import Solcore.Prove.Load.PreludeDocument
import Solcore.Prove.Load.Fragment
import Solcore.Prove.Load.Labels
import Solcore.Prove.Load.QuoteSyntax

/-!
# Loading SAIL documents: the command

`solcore_load <Namespace> from "<file>" hash "<hash>"` reads a SAIL document while the file that
holds the command is elaborated and adds, under the namespace, a constant for each
definition's identity, signature, ledger, source and body, the library's program, and the
facts that its numbering holds (`Numbered`, `ProgramSorted`, and over the libraries under it
`Program.Extends`, `ProgramApart` and `ProgramDistinct`). A library is loaded on the one it
depends on, and a library that depends on none on the prelude, which `solcore_load_prelude`
adds from the loader's own document. `#solcore_left_out <Namespace>` lists what the library
leaves out, and `solcore_position% <constant>` is a loaded entry's position in its list.

The data is added as definitions the kernel checks and no code is compiled for it, so a
loaded constant is a term for proofs and not a value to run; `readLibrary` gives the values.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean Elab Command Meta
open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem
open Solcore.SourceSemantics

/-! ## Values as terms -/

instance : ToExpr Resolved.DeclarationId where
  toTypeExpr := mkConst ``Resolved.DeclarationId
  toExpr id := mkConst (idPlaceholder id)

instance : ToExpr Syntax.FunctionDecl where
  toTypeExpr := mkConst ``Syntax.FunctionDecl
  toExpr d := if d == emptyFunctionDecl then mkConst ``emptyFunctionDecl else toExpr (α := Syntax.Located Syntax.FunctionDeclValue) d

instance : ToExpr Syntax.EnumConstructor where
  toTypeExpr := mkConst ``Syntax.EnumConstructor
  toExpr d := if d == emptyEnumConstructor then mkConst ``emptyEnumConstructor else toExpr (α := Syntax.Located Syntax.EnumConstructorValue) d

instance : ToExpr Syntax.EnumDecl where
  toTypeExpr := mkConst ``Syntax.EnumDecl
  toExpr d := if d == emptyEnumDecl then mkConst ``emptyEnumDecl else toExpr (α := Syntax.Located Syntax.EnumDeclValue) d

instance : ToExpr Syntax.TraitMethod where
  toTypeExpr := mkConst ``Syntax.TraitMethod
  toExpr d := if d == emptyTraitMethod then mkConst ``emptyTraitMethod else toExpr (α := Syntax.Located Syntax.TraitMethodValue) d

instance : ToExpr Syntax.TraitDecl where
  toTypeExpr := mkConst ``Syntax.TraitDecl
  toExpr d := if d == emptyTraitDecl then mkConst ``emptyTraitDecl else toExpr (α := Syntax.Located Syntax.TraitDeclValue) d

instance : ToExpr Syntax.ImplMethod where
  toTypeExpr := mkConst ``Syntax.ImplMethod
  toExpr d := if d == emptyImplMethod then mkConst ``emptyImplMethod else toExpr (α := Syntax.Located Syntax.ImplMethodValue) d

instance : ToExpr Syntax.ImplDecl where
  toTypeExpr := mkConst ``Syntax.ImplDecl
  toExpr d := if d == emptyImplDecl then mkConst ``emptyImplDecl else toExpr (α := Syntax.Located Syntax.ImplDeclValue) d

deriving instance ToExpr for Resolved.LocalId
deriving instance ToExpr for TypeVarId
deriving instance ToExpr for TypeParameterId
deriving instance ToExpr for IntegerWidth
deriving instance ToExpr for FixedInteger
deriving instance ToExpr for BuiltinType
deriving instance ToExpr for TypeConstructorId
deriving instance ToExpr for Ty
deriving instance ToExpr for Scheme
deriving instance ToExpr for BuiltinTraitId
deriving instance ToExpr for ProgramTraitId
deriving instance ToExpr for BuiltinImplId
deriving instance ToExpr for ProgramImplId

instance : ToExpr ProgramPredicate where
  toTypeExpr := mkConst ``ProgramPredicate
  toExpr predicate :=
    mkApp5 (mkConst ``TraitResolution.Predicate.mk [0, 0]) (mkConst ``ProgramTraitId)
      (mkConst ``Ty) (toExpr predicate.trait) (toExpr predicate.subject)
      (toExpr predicate.arguments)

mutual

def evidenceExpr : TypedTraitResolution.Evidence → Lean.Expr
  | .byImpl goal implId premises =>
      mkApp6 (mkConst ``TraitResolution.Evidence.byImpl [0, 0, 0]) (mkConst ``ProgramTraitId)
        (mkConst ``Ty) (mkConst ``ProgramImplId) (toExpr goal) (toExpr implId)
        (evidenceListExpr premises)
  | .byAssumption goal =>
      mkApp4 (mkConst ``TraitResolution.Evidence.byAssumption [0, 0, 0])
        (mkConst ``ProgramTraitId) (mkConst ``Ty) (mkConst ``ProgramImplId) (toExpr goal)

def evidenceListExpr : List TypedTraitResolution.Evidence → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [0]) (mkConst ``TypedTraitResolution.Evidence)
  | evidence :: rest =>
      mkApp3 (mkConst ``List.cons [0]) (mkConst ``TypedTraitResolution.Evidence)
        (evidenceExpr evidence) (evidenceListExpr rest)

end

instance : ToExpr TypedTraitResolution.Evidence where
  toTypeExpr := mkConst ``TypedTraitResolution.Evidence
  toExpr := evidenceExpr

deriving instance ToExpr for PredicateEvidence
deriving instance ToExpr for RequirementId
deriving instance ToExpr for SolvedRequirement
deriving instance ToExpr for OccurrenceId
deriving instance ToExpr for ExpressionId
deriving instance ToExpr for StatementId
deriving instance ToExpr for NodeId
deriving instance ToExpr for LocalSchemeRequirement
deriving instance ToExpr for TypedBinder
deriving instance ToExpr for DeclarationInstantiation
deriving instance ToExpr for ProgramDataConstructorId
deriving instance ToExpr for DataConstructorInstantiation
deriving instance ToExpr for CoercionStep
deriving instance ToExpr for ConstantValue, ConstantValues
deriving instance ToExpr for IntegerLiteralResolution
deriving instance ToExpr for MatchPatternSource
deriving instance ToExpr for MatchPatternInstruction
deriving instance ToExpr for MatchPatternResolution
deriving instance ToExpr for TypedMatchPattern
deriving instance ToExpr for IndirectCallResolution
deriving instance ToExpr for WordOpcode
deriving instance ToExpr for BuiltinFunctionId
deriving instance ToExpr for ReferenceResolution
deriving instance ToExpr for CallResolution
deriving instance ToExpr for TypedMatchCase
deriving instance ToExpr for MatchResolution
deriving instance ToExpr for PlaceProjection
deriving instance ToExpr for PlaceResolution
deriving instance ToExpr for AssignmentResolution
deriving instance ToExpr for ForItemForm
deriving instance ToExpr for StringPrim
deriving instance ToExpr for ExpressionForm
deriving instance ToExpr for ExpressionNode
deriving instance ToExpr for Solcore.Evm.Opcode
deriving instance ToExpr for Solcore.Evm.Yul.Var
deriving instance ToExpr for Solcore.Evm.Yul.Callee
deriving instance ToExpr for Solcore.Evm.Yul.Literal
deriving instance ToExpr for Solcore.Evm.Yul.Expr
deriving instance ToExpr for Solcore.Evm.Yul.Args
deriving instance ToExpr for Solcore.Evm.Yul.Stmt
deriving instance ToExpr for Solcore.Evm.Yul.Cases
deriving instance ToExpr for Solcore.Evm.Yul.Block
deriving instance ToExpr for StatementForm
deriving instance ToExpr for StatementNode
deriving instance ToExpr for Node
deriving instance ToExpr for TypedSource
deriving instance ToExpr for ProgramFunctionParameter
deriving instance ToExpr for ConstrainedDeclarationScheme
deriving instance ToExpr for ProgramFunctionSignature
deriving instance ToExpr for ProgramTraitMethodId
deriving instance ToExpr for ProgramTraitMethodSignature
deriving instance ToExpr for ProgramTraitSignature
deriving instance ToExpr for ProgramImplMethodId
deriving instance ToExpr for ProgramImplMethodSignature
deriving instance ToExpr for ProgramImplementationSignature
deriving instance ToExpr for ProgramDataConstructorSignature
deriving instance ToExpr for ProgramDataSignature
deriving instance ToExpr for ProgramContractSignature

instance : ToExpr ProgramImplRule where
  toTypeExpr := mkConst ``ProgramImplRule
  toExpr r := mkAppN (mkConst ``TraitResolution.ImplRule.mk [0, 0, 0]) #[
    mkConst ``ProgramTraitId, mkConst ``Ty, mkConst ``ProgramImplId, toExpr r.id,
    toExpr r.head, toExpr r.wherePredicates, toExpr r.isDefault]

deriving instance ToExpr for ContractField
deriving instance ToExpr for ContractMethod
deriving instance ToExpr for ContractFallback
deriving instance ToExpr for ContractInfo

/-- A term with each identity's placeholder replaced by the identity's constant. -/
def resolveIds (constants : Std.HashMap Name Name) (term : Lean.Expr) :
    Except String Lean.Expr :=
  let resolved := term.replace fun
    | .const name _ => constants[name]?.map (mkConst ·)
    | _ => none
  let left := resolved.find? fun
    | .const name _ => isIdPlaceholder name
    | _ => false
  match left with
  | some unresolved => .error s!"no constant stands for the identity {unresolved}"
  | none => .ok resolved

def listType (element : Lean.Expr) : Lean.Expr := mkApp (mkConst ``List [0]) element

def listExpr (element : Lean.Expr) (values : Array Lean.Expr) : Lean.Expr :=
  values.foldr (fun value rest => mkApp3 (mkConst ``List.cons [0]) element value rest)
    (mkApp (mkConst ``List.nil [0]) element)

/-- The node terms of a loaded `<fn>.source`, in occurrence order. Project the public
`TypedSource.nodes` field so consumers need no knowledge of the source constructor. -/
def nodeTerms (source : Name) : MetaM (Array Lean.Expr) := do
  let info ← getConstInfo source
  unless info.type.isConstOf ``TypedSource do
    throwError "{source} is not a loaded TypedSource"
  let nodes ← whnf (mkApp (mkConst ``TypedSource.nodes) (mkConst source))
  let some terms ← getListLit? nodes | throwError "{source} has no literal list of nodes"
  return terms

/-! ## Names in Lean -/

/-- The parts of a name between dots, a dot inside an impl's head not counted. -/
def nameParts (name : String) : List String := Id.run do
  let mut depth := 0
  let mut previous := ' '
  let mut current := ""
  let mut parts := #[]
  for character in name.toList do
    if character == '<' || character == '(' then
      depth := depth + 1
    if (character == '>' && previous != '-') || character == ')' then
      depth := depth - 1
    if character == '.' && depth == 0 then
      parts := parts.push current
      current := ""
    else
      current := current.push character
    previous := character
  return (parts.push current).toList

/-- A definition's constants are under this name: the namespace, then the document's name
without its library, split at the dots: `std:std.impl#Eq<word>.eq` under `Sol.Std` is
`Sol.Std.std.«impl#Eq<word>».eq`. -/
def leanName (namespaceName : Name) (name : String) : Name :=
  let path := match name.splitOn ":" with
    | _ :: rest@(_ :: _) => ":".intercalate rest
    | _ => name
  (nameParts path).foldl Name.str namespaceName

/-! ## Loaded libraries -/

/-- A library a file has loaded. -/
structure Loaded where
  /-- The namespace of its constants. -/
  namespaceName : Name
  /-- The library as read, without its bodies. -/
  library : NamedEntries
  dependency : Option LibraryIdentity
  /-- The SAIL resolver is needed only by another SAIL reading. -/
  sailCatalog : Option Catalog := none
  positions : Std.HashMap String BodyPositions := {}
  /-- The names of the functions whose bodies are loaded, in the order of the library's own
  `Program.functions`, and of the methods, in the order of its `Program.methods`. -/
  definitions : Array String
  methods : Array String
  /-- The constant of its program, and of its own program: the same for a library on no
  other. -/
  program : Name
  own : Name
  /-- The namespaces of the libraries under it, the lowest first. -/
  under : Array Name
  /-- Each identity's placeholder with its constant: the library's and those of the library
  under it. -/
  ids : Array (Name × Name)
  /-- Source root or document directory for diagnostics. -/
  documentDir : Option System.FilePath := none
  /-- The document it was read from, which a later document's labels read again for its bodies
  (`programOf`). -/
  documentPath : Option System.FilePath := none

initialize libraries : SimplePersistentEnvExtension Loaded (Array Loaded) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-! ## Adding the constants -/

def addData (name : Name) (type value : Lean.Expr) : CoreM Unit := do
  addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .regular 1, safety := .safe }
  enableRealizationsForConst name

def addFact (name : Name) (type proof : Lean.Expr) : CoreM Unit :=
  addDecl <| .thmDecl { name, levelParams := [], type, value := proof }

/-- A proof of a structure whose fields are equations between closed terms that
reduce to the same value: each by reflexivity, so the kernel does the reduction. -/
def proveByReflexivity (constructor : Name) (parameters : Array Lean.Expr) :
    MetaM Lean.Expr := do
  let mut proof := mkAppN (mkConst constructor) parameters
  let mut type ← instantiateForall (← getConstInfo constructor).type parameters
  for fieldName in getStructureFields (← getEnv) constructor.getPrefix do
    let .forallE _ field rest _ := type
      | throwError "{constructor} has no field {fieldName}"
    let some (carrier, left, _) := (← whnf field).eq?
      | throwError "a field of {constructor} is no equation"
    let step := mkApp2 (mkConst ``Eq.refl [Level.one]) carrier left
    proof := mkApp proof step
    type := rest.instantiate1 step
  return proof

instance : ToExpr Workspace.PathSegment where
  toTypeExpr := mkConst ``Workspace.PathSegment
  toExpr s := mkApp2 (mkConst ``Workspace.PathSegment.mk) (mkStrLit s.text)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

deriving instance ToExpr for Workspace.ExternalLibraryName
deriving instance ToExpr for Workspace.LibraryId

def moduleOfSegments (library : Workspace.LibraryId) (first : Workspace.PathSegment)
    (rest : List Workspace.PathSegment) : Workspace.ModuleId :=
  ⟨library, ⟨first :: rest, List.cons_ne_nil _ _⟩⟩

def moduleExpr (m : Workspace.ModuleId) : Lean.Expr :=
  match h : m.path.segments with
  | x :: xs => mkApp3 (mkConst ``moduleOfSegments) (toExpr m.library) (toExpr x) (toExpr xs)
  | [] => False.elim (m.path.nonempty h)

/-- A proof that the program of the libraries in `under` (the lowest first) holds no
identity of `module`: each library's own program is sorted in a module that differs. -/
def apartProof (scope : Lean.Expr) (under : Array Name) : MetaM Lean.Expr := do
  let mut lower : Option Lean.Expr := none
  for ancestor in under do
    let yes ← mkEqRefl (mkConst ``Bool.true)
    let step ← mkAppOptM ``ProgramSorted.apart
      #[none, none, some (mkConst (ancestor ++ `sorted)), some scope, some yes]
    lower := some (← match lower with
      | none => pure step
      | some proof => mkAppM ``ProgramApart.extend #[proof, step])
  match lower with
  | some proof => pure proof
  | none => throwError "a library on no other has no library under it"

/-- Publish the producer's own program over the checked prefix. All positions follow the
input lists, including the implementation rules pinned in native method definitions. -/
def addFragment (namespaceName : Name) (fragment : Fragment) (base : Option Loaded) :
    MetaM Loaded := do
  unless fragment.dependency == base.map (·.library.identity) do
    throwError "dependency mismatch for {fragment.identity.name}: expected {repr fragment.dependency}, got {repr (base.map (·.library.identity))}"
  let library ← ofExcept (fragment.entries)

  let constantOf (name : String) : Name := leanName namespaceName name
  -- Each definition's constants have a name of their own.
  let mut ids : Array (Name × Name) := (base.map (·.ids)).getD #[]
  let mut taken : Std.HashSet Name := {}
  for name in library.ids.map (·.1) ++ library.methodFunctions.map (·.1) do
    let constant := constantOf name
    if taken.contains constant || (← getEnv).contains (constant ++ `id) then
      throwError "{name} would be {constant} in Lean, which is taken"
    taken := taken.insert constant
  let inherited := Std.HashMap.ofList ids.toList
  for (name, _, declaration) in library.ids do
    if let some previous := inherited[idPlaceholder declaration]? then
      throwError "{name} shares a declaration identity with {previous} in its prefix"
    ids := ids.push (idPlaceholder declaration, constantOf name ++ `id)
  let table : Std.HashMap Name Name :=
    ids.foldl (fun table (key, value) => table.insert key value) {}
  let term {α : Type} [ToExpr α] (value : α) : MetaM Lean.Expr :=
    match resolveIds table (toExpr value) with
    | .ok term => pure term
    | .error message => throwError message
  -- Identities.
  let moduleName := namespaceName ++ `module
  addData moduleName (mkConst ``Workspace.ModuleId) (moduleExpr library.module)
  for (name, _, declaration) in library.ids do
    let owner := if declaration.moduleId == library.module then mkConst moduleName else moduleExpr declaration.moduleId
    addData (constantOf name ++ `id) (mkConst ``Resolved.DeclarationId)
      (mkApp2 (mkConst ``Resolved.DeclarationId.mk) owner
        (mkRawNatLit declaration.declarationIndex))
  let scope := namespaceName ++ `scope
  let scopeTerm ← match fragment.scope with
    | .module m => pure (mkApp (mkConst ``IdScope.module)
        (if m == library.module then mkConst moduleName else moduleExpr m))
    | .declarations ds => pure (mkApp (mkConst ``IdScope.declarations) (← term ds))
    | .modules ms stride => pure (mkApp2 (mkConst ``IdScope.modules)
        (listExpr (mkConst ``Workspace.ModuleId) (ms.toArray.map fun m =>
          if m == library.module then mkConst moduleName else moduleExpr m))
        (mkRawNatLit stride))
  addData scope (mkConst ``IdScope) scopeTerm
  -- The catalog's entries.
  for (name, signature) in library.dataTypes do
    addData (constantOf name ++ `signature) (mkConst ``ProgramDataSignature) (← term signature)
  for (name, signature) in library.traits do
    addData (constantOf name ++ `signature) (mkConst ``ProgramTraitSignature) (← term signature)
  let some methodsField :=
      (getStructureFields (← getEnv) ``ProgramImplementationSignature).findIdx? (· == `methods)
    | throwError "ProgramImplementationSignature has no field methods"
  for (name, signature) in library.implementations do
    let functions := (library.methodFunctions.filter (·.2.1 == name)).map (·.1)
    for (function, method) in functions.zip signature.methods.toArray do
      addData (constantOf function ++ `id) (mkConst ``ProgramImplMethodId) (← term method.id)
      addData (constantOf function ++ `signature) (mkConst ``ProgramImplMethodSignature)
        (← term method)
    -- The impl names its methods' signatures by their constants.
    let whole ← term { signature with methods := [] }
    let methods := listExpr (mkConst ``ProgramImplMethodSignature)
      (functions.map fun function => mkConst (constantOf function ++ `signature))
    addData (constantOf name ++ `signature) (mkConst ``ProgramImplementationSignature)
      (mkAppN whole.getAppFn (whole.getAppArgs.set! methodsField methods))
  for (name, signature) in library.functions do
    addData (constantOf name ++ `signature) (mkConst ``ProgramFunctionSignature)
      (← term signature)
  -- Bodies: the ledger, the source, the fact that both are numbered, the definition.
  let addBody (constant : Name) (body : BodyDefinition) : MetaM Lean.Expr := do
    let requirements := mkConst (constant ++ `requirements)
    let source := mkConst (constant ++ `source)
    addData (constant ++ `requirements) (listType (mkConst ``SolvedRequirement))
      (← term body.solvedRequirements)
    addData (constant ++ `source) (mkConst ``TypedSource) (← term body.source)
    addFact (constant ++ `numbered) (mkApp2 (mkConst ``Numbered) requirements source)
      (← proveByReflexivity ``Numbered.mk #[requirements, source])
    return mkApp6 (mkConst ``BodyDefinition.mk) (← term body.owner) (← term body.type)
      (← term body.resultType) (toExpr body.returnComptime) requirements source
  for (name, definition) in library.definitions do
    let constant := constantOf name
    addData (constant ++ `definition) (mkConst ``FunctionDefinition)
      (mkApp (mkConst ``FunctionDefinition.mk) (← addBody constant definition.body))
  let mut headers : Array (List ProgramImplRule × Name) := #[]
  for (name, definition) in library.methods do
    let constant := constantOf name
    let header ← match definition.headerRecipe with
      | .primarySuffix => pure (mkConst ``MethodHeaderRecipe.primarySuffix)
      | .native rules => do
        let constant ← match headers.find? (·.1 == rules) with
          | some (_, h) => pure h
          | none => do
            let h := Name.num (namespaceName ++ `headerRules) headers.size
            addData h (listType (mkConst ``ProgramImplRule)) (← term rules)
            pure h
        if !headers.any (·.2 == constant) then headers := headers.push (rules, constant)
        pure (mkApp (mkConst ``MethodHeaderRecipe.native) (mkConst constant))
    addData (constant ++ `definition) (mkConst ``MethodDefinition)
      (mkApp3 (mkConst ``MethodDefinition.withHeader) (mkConst (constant ++ `id))
        (← addBody constant definition.body) header)
  -- The program: the library's own lists, after those of the library under it.
  let constants (names : Array String) (suffix : Name) : Array Lean.Expr :=
    names.map fun name => mkConst (constantOf name ++ suffix)
  let implementations := constants (library.implementations.map (·.1)) `signature
  let rules ← if fragment.program.signatures.implRules == library.implementations.toList.map (·.2.implRule) then
      pure (listExpr (mkConst ``ProgramImplRule)
        (implementations.map (mkApp (mkConst ``ProgramImplementationSignature.implRule) ·)))
    else term fragment.program.signatures.implRules
  for (name, sig) in library.contractSignatures do
    addData (constantOf name ++ `signature) (mkConst ``ProgramContractSignature) (← term sig)
  let contractSignatures := constants (library.contractSignatures.map (·.1)) `signature
  let signatures := mkApp6 (mkConst ``ProgramSignatures.mk)
    (listExpr (mkConst ``ProgramFunctionSignature)
      (constants (library.functions.map (·.1)) `signature))
    rules
    (listExpr (mkConst ``ProgramTraitSignature)
      (constants (library.traits.map (·.1)) `signature))
    (listExpr (mkConst ``ProgramImplementationSignature) implementations)
    (listExpr (mkConst ``ProgramDataSignature)
      (constants (library.dataTypes.map (·.1)) `signature))
    (listExpr (mkConst ``ProgramContractSignature) contractSignatures)
  let own := mkApp3 (mkConst ``Program.mk) signatures
    (listExpr (mkConst ``FunctionDefinition)
      (constants (library.definitions.map (·.1)) `definition))
    (listExpr (mkConst ``MethodDefinition)
      (constants (library.methods.map (·.1)) `definition))
  let program := namespaceName ++ `program
  let ownName := if base.isSome then namespaceName ++ `own else program
  let under := match base with
    | some base => base.under.push base.namespaceName
    | none => #[]
  addData ownName (mkConst ``Program) own
  addFact (namespaceName ++ `sorted)
    (mkApp2 (mkConst ``ProgramSorted) (mkConst scope) (mkConst ownName))
    (← proveByReflexivity ``ProgramSorted.mk #[mkConst scope, mkConst ownName])
  let distinct := mkApp (mkConst ``ProgramDistinct) (mkConst program)
  match base with
  | none =>
      addFact (namespaceName ++ `distinct) distinct
        (← mkAppM ``ProgramSorted.distinct #[mkConst (namespaceName ++ `sorted)])
  | some base =>
      -- The library's lists after those of the libraries under it, which hold no identity
      -- of its module, so that no identity occurs twice.
      addData program (mkConst ``Program)
        (mkApp2 (mkConst ``Program.extend) (mkConst base.program) (mkConst ownName))
      addFact (namespaceName ++ `extends)
        (mkApp2 (mkConst ``Program.Extends) (mkConst base.program) (mkConst program))
        (mkApp2 (mkConst ``Program.extends_extend) (mkConst base.program) (mkConst ownName))
      if library.module != base.library.module then
        let differ ← mkAppM ``Ne #[mkConst moduleName, mkConst (base.namespaceName ++ `module)]
        addFact (namespaceName ++ `module_ne) differ (← mkDecideProof differ)
      addFact (namespaceName ++ `apart)
        (mkApp2 (mkConst ``ProgramApart) (mkConst scope) (mkConst base.program))
        (← apartProof (mkConst scope) under)
      addFact (namespaceName ++ `distinct) distinct
        (← mkAppM ``ProgramDistinct.extend #[mkConst (base.namespaceName ++ `distinct),
          mkConst (namespaceName ++ `apart), mkConst (namespaceName ++ `sorted)])
  -- Contract metadata, the name table and what is left out.
  for contract in library.contracts do
    addData (constantOf contract.name ++ `contract) (mkConst ``ContractInfo) (← term contract)
  addData (namespaceName ++ `contracts) (listType (mkConst ``ContractInfo))
    (listExpr (mkConst ``ContractInfo) (constants (library.contracts.map (·.name)) `contract))
  let string := mkConst ``String
  let named := mkApp2 (mkConst ``Prod [0, 0]) string (mkConst ``Resolved.DeclarationId)
  addData (namespaceName ++ `names) (listType named)
    (listExpr named (library.ids.map fun (name, _, _) =>
      mkApp4 (mkConst ``Prod.mk [0, 0]) string (mkConst ``Resolved.DeclarationId)
        (mkStrLit name) (mkConst (constantOf name ++ `id))))
  addData (namespaceName ++ `leftOut) (toTypeExpr (List (String × String × String)))
    (toExpr (library.leftOut.toList.map fun entry => (entry.name, entry.what, entry.reason)))
  return {
    namespaceName
    dependency := fragment.dependency
    positions := fragment.positions
    library := { library with definitions := #[], methods := #[] }
    definitions := library.definitions.map (·.1)
    methods := library.methods.map (·.1)
    program
    own := ownName
    under
    ids }

/-- Common entry point for program producers. The optional catalog is carried only for
subsequent SAIL reads. Diagnostic roots and origins do not enter the proof-facing nodes. -/
def publish (id : Ident) (fragment : Fragment) (base : Option Loaded)
    (directory : Option System.FilePath := none) (sailCatalog : Option Catalog := none)
    (documentPath : Option System.FilePath := none) :
    CommandElabM Unit := do
  let namespaceName := (← getCurrNamespace) ++ id.getId
  let entry ← liftTermElabM (addFragment namespaceName fragment base)
  modifyEnv (libraries.addEntry · { entry with documentDir := directory, sailCatalog, documentPath })

def register (id : Ident) (library : Library) (base : Option Loaded)
    (documentDir : Option System.FilePath := none) (documentPath : Option System.FilePath := none) :
    CommandElabM Unit :=
  publish id (.ofLibrary library) base documentDir (some library.catalog) documentPath

/-- The checked document and the imported library it extends. -/
structure Document where
  library : Library
  base : Loaded
  directory : Option System.FilePath
  path : Option System.FilePath := none

def Document.register (doc : Document) (id : Ident) : CommandElabM Unit :=
  Load.register id doc.library (some doc.base) doc.directory doc.path

/-- The executable program of a loaded library, for its labels to run on: the registry keeps no
bodies, so each library under it, the lowest first, and then itself, is read again from its
document, and checked to be the reading registered. -/
def programOf (base : Loaded) : CommandElabM SourceSemantics.Program := do
  let state := libraries.getState (← getEnv)
  let mut program : SourceSemantics.Program := ⟨⟨[], [], [], [], [], []⟩, [], []⟩
  let mut lower : Option Library := none
  for name in base.under.push base.namespaceName do
    let some entry := state.find? fun loaded =>
        loaded.namespaceName == name && loaded.sailCatalog.isSome
      | throwError "library {name} under {base.namespaceName} is no SAIL reading"
    let read {α : Type} (result : D α) : CommandElabM α :=
      match result with
      | .ok value => pure value
      | .error (.bad message) | .error (.form message) =>
          throwError "library {entry.library.name}, read again for a label: {message}"
    let library ← if entry.library.name == preludeName then read readPrelude else
      let some path := entry.documentPath
        | throwError "library {entry.library.name} has no document to read again for a label"
      let text ← IO.FS.readFile path
      let json ← match Json.parse text with
        | .ok json => pure json
        | .error error => throwError "{path}: {error}"
      let digest := Digest.document json
      unless digest == entry.library.hash do
        throwError "library {entry.library.name}'s document {path} has digest {digest}; \
          it was loaded at {entry.library.hash}"
      read (readLibraryWithLabels program lower json)
    unless library.hash == entry.library.hash &&
        library.definitions.map Prod.fst == entry.definitions &&
        library.methods.map Prod.fst == entry.methods do
      throwError "library {entry.library.name}'s document differs from its loading"
    program := program.extend library.ownProgram
    lower := some library
  return program

/-- Read the document and check the format, stated hash, digest and imported dependency. -/
def readDocument (path hash : TSyntax `str) : CommandElabM Document := do
  let fail {α : Type} (message : String) : CommandElabM α :=
    throwErrorAt path "{path.getString}: {message}"
  let ofD {α : Type} (result : D α) : CommandElabM α :=
    match result with
    | .ok value => pure value
    | .error (.bad message) => fail message
    | .error (.form form) => fail s!"the loader does not take this form: {form}"
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  let text ← match ← (IO.FS.readFile (directory / path.getString)).toBaseIO with
    | .ok text => pure text
    | .error error => fail (toString error)
  let json ← match Json.parse text with
    | .ok json => pure json
    | .error error => fail error
  let format ← ofD (stringField json "format")
  unless format = "solcore.sail/1" do
    fail s!"the document's format is {format}, not solcore.sail/1"
  let documentHash ← ofD (stringField json "hash")
  unless hash.getString = documentHash do
    throwErrorAt hash "the document's hash is {documentHash}"
  let name ← ofD (stringField json "library")
  if name = preludeName then
    fail s!"library {name} is the loader's own and is not loaded from a document"
  -- A native control can share the public library name in a different namespace.
  -- Resolve document dependencies and duplicate document loads among SAIL readings.
  let loaded := (libraries.getState (← getEnv)).filter (·.sailCatalog.isSome)
  if loaded.any (·.library.name == name) then
    fail s!"library {name} is already loaded"
  let dependencies ← ofD do (← listField json "depends").mapM fun dependency => do
    pure (← stringField dependency "library", ← stringField dependency "hash")
  let depends := dependencies.map (·.1)
  -- A library is on the one it depends on, and on the prelude when it depends on none.
  let base ← match depends with
    | [] =>
        match loaded.find? (·.library.name == preludeName) with
        | some base => pure base
        | none => fail "the prelude is not loaded (import Solcore.Prove.Load)"
    | [dependency] =>
        match loaded.find? (·.library.name == dependency) with
        | some base => pure base
        | none => fail s!"it depends on library {dependency}, which is not loaded"
    | _ => fail s!"it depends on {depends.length} libraries; only one dependency loads yet"
  -- A document written against another reading of its dependency is told before its digest.
  if let [(library, dependencyHash)] := dependencies then
    unless dependencyHash = base.library.hash do
      fail s!"it was written against library {library} of hash {dependencyHash}; \
        the one loaded has hash {base.library.hash}"
  -- An integrity check: the digest tells an edited or stale document, not who wrote it.
  let digest := Digest.document json
  unless digest = documentHash do
    fail s!"the document's digest is {digest}; its header states {documentHash}"
  let some catalog := base.sailCatalog | fail s!"library {base.library.name} has no SAIL resolver catalog"
  let lower : Library := { base.library with catalog, dependency := base.dependency }
  let first ← ofD (readLibrary (some lower) json)
  let library ← if first.labelRequests.isEmpty then pure first else
    ofD (resolveLabels (← programOf base) (some lower) json first)
  return ⟨library, base, (directory / path.getString).parent, some (directory / path.getString)⟩

def load (id : Ident) (path hash : TSyntax `str) : CommandElabM Unit := do
  (← readDocument path hash).register id

/--
`solcore_load L from "doc.sail.json" hash "…"` adds the SAIL document as a program under `L`. The
document must be of the format `solcore.sail/1` and state that hash, and the library it depends
on must be loaded, at the hash the document was written against.
-/
elab "solcore_load " id:ident " from " path:str &" hash " stated:str : command =>
  load id path stated

/--
`solcore_load_prelude L` loads `preludeDocument` under `L`. A SAIL program extends
this library, which supplies `sum`, `Str` and the arity-indexed implementations of `invokable`.
-/
elab "solcore_load_prelude " id:ident : command => do
  if (libraries.getState (← getEnv)).any (fun lib => lib.sailCatalog.isSome && lib.library.name == preludeName) then
    throwErrorAt id "the prelude is already loaded"
  match readPrelude with
  | .ok library => register id library none
  | .error (.bad message) => throwErrorAt id "the prelude's document: {message}"
  | .error (.form form) => throwErrorAt id "the prelude's document has a refused form: {form}"

/-- The names an identifier may stand for in a namespace: under it, then under each namespace
around it. -/
def namesIn (id : Name) : Name → List Name
  | .anonymous => [id]
  | .str outer inner => (Name.str outer inner ++ id) :: namesIn id outer
  | .num outer inner => (Name.num outer inner ++ id) :: namesIn id outer

/--
`#solcore_left_out L` lists what the library loaded as `L` leaves out: each definition
without a signature and each body that is not loaded, with the reason. With `summary` it
gives the count for each reason.
-/
elab "#solcore_left_out " id:ident summary:(&" summary")? : command => do
  let loaded := libraries.getState (← getEnv)
  let some entry := (namesIn id.getId (← getCurrNamespace)).findSome? fun name =>
      loaded.find? (·.namespaceName == name)
    | throwErrorAt id "no library is loaded as {id}"
  let lines :=
    if summary.isSome then
      entry.library.leftOutSummary.map fun (what, reason, count) =>
        s!"{count} {what}: {reason}"
    else
      entry.library.leftOut.toList.map fun entry =>
        s!"{entry.what} {entry.name}: {entry.reason}"
  logInfo (if lines.isEmpty then "nothing is left out" else "\n".intercalate lines)

/--
`solcore_position% C` is the position of a loaded constant in its library's own list: of
`X.signature` among the library's functions, traits, impls or data types, and of
`X.definition` among its loaded bodies of functions or of methods. It is the index a fact
by position takes, so that no test or proof writes the number.
-/
elab "solcore_position% " id:ident : term => do
  let constant ← realizeGlobalConstNoOverloadWithInfo id
  let .str owner kind := constant
    | throwErrorAt id "{constant} is no signature or definition of a loaded library"
  for entry in libraries.getState (← getEnv) do
    let lists :=
      if kind == "signature" then
        [entry.library.functions.map (·.1), entry.library.traits.map (·.1),
          entry.library.implementations.map (·.1), entry.library.dataTypes.map (·.1),
          entry.library.contractSignatures.map (·.1)]
      else if kind == "definition" then [entry.definitions, entry.methods]
      else []
    for names in lists do
      if let some index := names.findIdx? (leanName entry.namespaceName · == owner) then
        return mkNatLit index
  throwErrorAt id "{constant} is in no list of a loaded library"

end Solcore.Prove.Load
