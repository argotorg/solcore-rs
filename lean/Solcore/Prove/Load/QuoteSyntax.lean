import Lean
import Solcore.Prove.Load.Basic

/-! Quotation of source declarations retained in native catalog signatures. -/

namespace Solcore.Prove.Load
open Lean

deriving instance ToExpr for Syntax.SourceOrigin
deriving instance ToExpr for Syntax.SourceId

instance : ToExpr Syntax.SourceSpan where
  toTypeExpr := mkConst ``Syntax.SourceSpan
  toExpr s := if s == emptySpan then mkConst ``emptySpan else
    mkApp3 (mkConst ``Syntax.SourceSpan.mk) (toExpr s.source) (toExpr s.startByte) (toExpr s.endByte)

deriving instance ToExpr for Syntax.Located
deriving instance ToExpr for Syntax.CommentKind
deriving instance ToExpr for Syntax.Comment
deriving instance ToExpr for Syntax.NonemptyList
deriving instance ToExpr for Syntax.QualifiedNameValue
deriving instance ToExpr for Syntax.DelimitedList
deriving instance ToExpr for Syntax.NonemptyDelimitedList
deriving instance ToExpr for Syntax.TypeExprValue
deriving instance ToExpr for Syntax.Predicate
deriving instance ToExpr for Syntax.FunctionParameterValue
deriving instance ToExpr for Syntax.LambdaParameterValue
deriving instance ToExpr for Syntax.WhereClause
deriving instance ToExpr for Syntax.CoreLiteralValue
deriving instance ToExpr for Syntax.YulLiteralValue
deriving instance ToExpr for Syntax.YulExprValue
deriving instance ToExpr for Syntax.YulReturnClauseValue
deriving instance ToExpr for Syntax.YulStmtValue
deriving instance ToExpr for Syntax.YulCaseValue
deriving instance ToExpr for Syntax.UnaryOp
deriving instance ToExpr for Syntax.BinaryOp
deriving instance ToExpr for Syntax.ValueAssignOp
deriving instance ToExpr for Syntax.ExprValue
deriving instance ToExpr for Syntax.PatternValue
deriving instance ToExpr for Syntax.MatchCaseValue
deriving instance ToExpr for Syntax.MatchArmsValue
deriving instance ToExpr for Syntax.ForItemValue
deriving instance ToExpr for Syntax.StatementValue
deriving instance ToExpr for Syntax.DeriveAttributeValue
deriving instance ToExpr for Syntax.TypeAliasDeclValue
deriving instance ToExpr for Syntax.EnumConstructorValue
deriving instance ToExpr for Syntax.EnumDeclValue
deriving instance ToExpr for Syntax.FunctionModifiers
deriving instance ToExpr for Syntax.ReturnClause
deriving instance ToExpr for Syntax.FunctionSignature
deriving instance ToExpr for Syntax.FunctionDeclValue
deriving instance ToExpr for Syntax.TraitMethodValue
deriving instance ToExpr for Syntax.TraitDeclValue
deriving instance ToExpr for Syntax.ImplMethodValue
deriving instance ToExpr for Syntax.ImplDeclValue
deriving instance ToExpr for Syntax.ContractFieldValue
deriving instance ToExpr for Syntax.ConstructorDeclValue
deriving instance ToExpr for Syntax.FallbackDeclValue
deriving instance ToExpr for Syntax.ContractMemberValue
deriving instance ToExpr for Syntax.ContractMember
deriving instance ToExpr for Syntax.ContractDeclValue

end Solcore.Prove.Load
