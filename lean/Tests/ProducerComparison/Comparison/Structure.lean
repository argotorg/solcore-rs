import Lean.Data.Json
import Solcore.SourceSemantics.Program

/-! Lossless typed-node payloads for comparing independently numbered body catalogs. -/
open Lean Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.TypeSystem
namespace Comparison

def libraryName : Workspace.LibraryId → String
  | .main => "main"
  | .standard => "std"
  | .external n => n.segment.text

def moduleName (m : Workspace.ModuleId) : String :=
  libraryName m.library ++ ":" ++ ".".intercalate (m.path.segments.map (·.text))

def idKey (id : Resolved.DeclarationId) : String :=
  moduleName id.moduleId ++ "#" ++ toString id.declarationIndex

instance : ToJson Resolved.DeclarationId where
  toJson id := Json.mkObj [("declId", idKey id)]

instance : ToJson Syntax.SourceSpan where
  toJson s := json% {sourceSpan: [$(reprStr s.source.origin), $(s.source.path), $(s.startByte), $(s.endByte)]}

instance : ToJson UInt8 := ⟨fun b => toJson b.toNat⟩

instance : ToJson Core.Word := ⟨fun w => toJson w.val⟩

deriving instance ToJson for Evm.Opcode, Evm.Yul.Var, Evm.Yul.Callee, Evm.Yul.Literal
mutual
  private def yulExpr : Evm.Yul.Expr → Json
    | .lit l => json% {lit:$(l)}
    | .var v => json% {var:$(v)}
    | .call c args => json% {call:$(c), args:$(yulArgs args)}
  private def yulArgs : Evm.Yul.Args → List Json
    | .nil => []
    | .cons e es => yulExpr e :: yulArgs es
end

mutual
  private def yulStmt : Evm.Yul.Stmt → Json
    | .block b => json% {block:$(yulBlock b)}
    | .let_ vars e => json% {declare:$(vars), init:$(e.map yulExpr)}
    | .assign vars e => json% {assign:$(vars), value:$(yulExpr e)}
    | .expr e => json% {expr:$(yulExpr e)}
    | .if_ e b => json% {condition:$(yulExpr e), thenBody:$(yulBlock b)}
    | .switch e cs => json% {switchValue:$(yulExpr e), cases:$(yulCases cs)}
    | .for_ i e p b => json% {init:$(yulBlock i), condition:$(yulExpr e), post:$(yulBlock p), body:$(yulBlock b)}
    | .function n ps rs b => json% {function:$(n), params:$(ps), returns:$(rs), body:$(yulBlock b)}
    | .leave => "leave" | .break_ => "break" | .continue_ => "continue"
  private def yulBlock : Evm.Yul.Block → List Json
    | .nil => []
    | .cons s ss => yulStmt s :: yulBlock ss
  private def yulCases : Evm.Yul.Cases → List Json
    | .nil => []
    | .default_ b => [json% {defaultBody:$(yulBlock b)}]
    | .cons lit b cs => (json% {literal:$(lit), body:$(yulBlock b)}) :: yulCases cs
end

instance : ToJson Evm.Yul.Block := ⟨fun b => toJson (yulBlock b)⟩

deriving instance ToJson for Resolved.LocalId
deriving instance ToJson for TypeVarId
deriving instance ToJson for TypeParameterId
deriving instance ToJson for IntegerWidth
deriving instance ToJson for FixedInteger
deriving instance ToJson for BuiltinType
deriving instance ToJson for TypeConstructorId
deriving instance ToJson for Ty
deriving instance ToJson for Scheme
deriving instance ToJson for BuiltinTraitId
deriving instance ToJson for ProgramTraitId
deriving instance ToJson for BuiltinImplId
deriving instance ToJson for ProgramImplId
deriving instance ToJson for TraitResolution.Predicate
deriving instance ToJson for TraitResolution.Evidence
deriving instance ToJson for PredicateEvidence
deriving instance ToJson for RequirementId
deriving instance ToJson for SolvedRequirement
deriving instance ToJson for OccurrenceId
deriving instance ToJson for ExpressionId
deriving instance ToJson for StatementId
deriving instance ToJson for NodeId
deriving instance ToJson for LocalSchemeRequirement
deriving instance ToJson for TypedBinder
deriving instance ToJson for DeclarationInstantiation
deriving instance ToJson for ProgramDataConstructorId
deriving instance ToJson for DataConstructorInstantiation
deriving instance ToJson for CoercionStep

mutual
  private def constantJson : ConstantValue → Json
    | .unit => "unit"
    | .bool v => json% {bool: {value: $(v)}}
    | .word v => json% {word: {value: $(v)}}
    | .integer v => json% {integer: {value: $(v)}}
    | .product left right =>
      json% {product: {left: $(constantJson left), right: $(constantJson right)}}
    | .constructed i args =>
      json% {constructed: {instantiation: $(i), arguments: $(constantsJson args)}}
  private def constantsJson : ConstantValues → List Json
    | .nil => []
    | .cons head tail => constantJson head :: constantsJson tail
end

instance : ToJson ConstantValue := ⟨constantJson⟩

deriving instance ToJson for IntegerLiteralResolution
deriving instance ToJson for Syntax.CoreLiteralValue
deriving instance ToJson for Syntax.Located
deriving instance ToJson for MatchPatternSource
deriving instance ToJson for MatchPatternInstruction
deriving instance ToJson for MatchPatternResolution
deriving instance ToJson for TypedMatchPattern
deriving instance ToJson for IndirectCallResolution
deriving instance ToJson for WordOpcode
deriving instance ToJson for BuiltinFunctionId
deriving instance ToJson for ReferenceResolution
deriving instance ToJson for CallResolution
deriving instance ToJson for TypedMatchCase
deriving instance ToJson for MatchResolution
deriving instance ToJson for PlaceProjection
deriving instance ToJson for PlaceResolution
deriving instance ToJson for AssignmentResolution
deriving instance ToJson for Syntax.ValueAssignOp
deriving instance ToJson for ForItemForm
deriving instance ToJson for Syntax.UnaryOp
deriving instance ToJson for Syntax.BinaryOp
deriving instance ToJson for StringPrim
deriving instance ToJson for ExpressionForm
deriving instance ToJson for ExpressionNode
deriving instance ToJson for StatementForm
deriving instance ToJson for StatementNode
deriving instance ToJson for Node
deriving instance ToJson for TypedSource

def bodyRow (identity file : String) (body : SourceSemantics.BodyDefinition) : Json :=
  json% {kind:"body", name:$(identity), file:$(file), owner:$(toJson body.owner), source:$(toJson body.source),
    type:$(toJson body.type), resultType:$(toJson body.resultType), returnComptime:$(body.returnComptime),
    requirements:$(toJson body.solvedRequirements)}

def emit (j : Json) : IO Unit := IO.println j.compress

end Comparison
