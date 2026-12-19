import Solcore.Prove.Load.Body
import Solcore.Frontend.SourcePrelude.Head

/-! Typed declarations for invocation. The argument list is retained until its
dictionary has been selected, since packing alone does not determine arity. -/

namespace Solcore.Prove.Load.Callable
open Frontend Frontend.SourceInference SourceSemantics TypeSystem

/-- The dictionaries in the original shipped prefix, in their original order.
Later layers supply other arities when they select them. -/
def initialArities : List Nat := List.range 9

structure Dictionary where
  signature : ProgramImplementationSignature
  method : MethodDefinition

private def argumentPattern : List TypedBinder → PatternParts
  | [] => { source := .wildcard emptySpan emptySpan, type := .unit, resolution := .wildcard
            instructions := [.wildcard], requirements := [] }
  | [b] => { source := .binder emptySpan b.name, type := b.scheme.body, resolution := .binder b
             instructions := [.binder b], requirements := [] }
  | b :: next :: rest =>
    let tail := argumentPattern (next :: rest)
    tuplePattern [argumentPattern [b], tail] (.product b.scheme.body tail.type)
termination_by bs => bs.length

/-- The ordinary implementation at any declaration arity. The receiver receives
exactly its original number of operands, including one product-valued operand. -/
def dictionary (trait owner : Resolved.DeclarationId) (arity : Nat) : Dictionary := Id.run do
  let variables := parametersOf owner arity
  let types := variables.map Ty.parameter
  let packed := Ty.productMany types
  let result := Ty.parameter ⟨owner, arity⟩
  let fn := Ty.function packed result
  let params : List ProgramFunctionParameter := [⟨"self", fn, false⟩, ⟨"args", packed, false⟩]
  let sig : ProgramImplMethodSignature := {
    id := ⟨owner, 0⟩, traitMethod := ⟨trait, 0⟩, name := "invoke", parameters := params
    returnTypes := [result], returnComptime := false, wherePredicates := [], source := emptyImplMethod }
  let signature : ProgramImplementationSignature := {
    id := owner, parameters := variables ++ [⟨owner, arity⟩]
    head := Frontend.SourcePrelude.Callable.head trait owner arity, wherePredicates := [], methods := [sig]
    source := emptyImplDecl }
  let binder := fun (i : Nat) (name : String) (type : Ty) =>
    ({ id := ⟨owner, i⟩, name, scheme := .mono type } : TypedBinder)
  let self := binder 0 "self" fn
  let args := binder 1 "args" packed
  let expr := fun i => (⟨⟨owner, i⟩⟩ : ExpressionId)
  let stmt := fun i => (⟨⟨owner, i⟩⟩ : StatementId)
  let ref := fun i (b : TypedBinder) => Node.expression {
    id := expr i, span := emptySpan, type := b.scheme.body, form := .reference b.name (.local b.id) }
  let locals := types.zipIdx.map fun (t, i) => binder (2 + i) s!"x{i}" t
  let expanded := arity > 1
  let operands := if expanded then locals else if arity == 1 then [args] else []
  let root := if expanded then 2 else 0
  let call := root + 1
  let nodes := [
    Node.statement ⟨stmt root, emptySpan, result, .returnStmt (some (expr call))⟩,
    Node.expression { id := expr call, span := emptySpan, type := result
                      form := .call (expr (call + 1))
                        (operands.zipIdx.map fun (_, i) => expr (call + 2 + i))
                        (.indirect ⟨arity, packed, packed, []⟩) },
    ref (call + 1) self] ++ operands.zipIdx.map fun (b, i) => ref (call + 2 + i) b
  let nodes := if expanded then [
    Node.statement ⟨stmt 0, emptySpan, result, .matchWith {
      scrutinee := expr 1, hiddenScrutinee := ⟨owner, 2 + arity⟩
      cases := [⟨emptySpan, (argumentPattern locals).typed, [stmt root]⟩], defaultBody := none }⟩,
    ref 1 args] ++ nodes else nodes
  let body : BodyDefinition := {
    owner, type := functionType params result, resultType := result, solvedRequirements := []
    source := {owner, inputs := [self, args], roots := [.statement (stmt 0)], nodes} }
  return ⟨signature, {id := sig.id, body}⟩

end Solcore.Prove.Load.Callable
