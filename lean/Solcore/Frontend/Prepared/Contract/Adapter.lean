import Solcore.Frontend.Prepared.Contract.Syntax

/-! The body of a generated dispatch adapter, as source syntax. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Contract

open Syntax

private def tupleValue (s : SourceSpan) (e : Expr) : Expr := call s "TupleValue" [e]

private def binder (s : SourceSpan) (name : String) : Pattern := ⟨s, .binder ⟨s, name⟩⟩

private def unwrap (s : SourceSpan) (name : String) : Pattern :=
  ⟨s, .constructor none [] ⟨s, "TupleValue"⟩ (some ⟨s, ⟨binder s name, []⟩⟩)⟩

private def productExpr (s : SourceSpan) : List Expr → Expr
  | [] => unit s
  | [e] => e
  | e :: es => ⟨s, .tuple ⟨s, [e, productExpr s es]⟩⟩

private def productPattern (s : SourceSpan) : List Pattern → Pattern
  | [] => ⟨s, .tuple ⟨s, []⟩⟩
  | [p] => p
  | p :: ps => ⟨s, .tuple ⟨s, [p, productPattern s ps]⟩⟩

private def matchOne (s : SourceSpan) (scrutinee : Expr) (p : Pattern) (body : Statement) : Statement :=
  ⟨s, .matchWith ⟨s, ⟨scrutinee, []⟩⟩ ⟨s, ⟨[⟨s, ⟨p, ⟨s, [body]⟩⟩⟩], none⟩⟩⟩

/-- The compiler's adapter: each wrapped argument `$abi{i}` is matched as `TupleValue($field{i})`,
the first one outermost; the method is called; a sole wrapped result is returned as
`TupleValue(…)`, and several results are matched as `$result{i}` and returned with the wrapped
ones rewrapped. -/
def adapterBody (s : SourceSpan) (method : String) (plan : AdapterPlan) : Block :=
  let name := fun (prefix_ : String) (i : Nat) => prefix_ ++ toString i
  let args := plan.arguments.zipIdx.map fun (w, i) => ident s (name (if w then "$field" else "$abi") i)
  let value := call s method args
  let finish : Statement := if !plan.results.any id then ret value else
    match plan.results with
    | [true] => ret (tupleValue s value)
    | results =>
      let names := results.zipIdx.map fun (_, i) => name "$result" i
      let exprs := (results.zip names).map fun (w, n) => if w then tupleValue s (ident s n) else ident s n
      matchOne s value (productPattern s (names.map (binder s))) (ret (productExpr s exprs))
  let body := plan.arguments.zipIdx.foldr (fun (w, i) inner =>
    if w then matchOne s (ident s (name "$abi" i)) (unwrap s (name "$field" i)) inner else inner) finish
  ⟨s, [body]⟩

end Solcore.Frontend.Prepared.Contract
