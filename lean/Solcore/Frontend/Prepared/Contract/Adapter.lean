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

/-- `k` given `e` converted by `c`, from its wire type to its native type (`toNative`) or back.
A `TupleValue` is matched as `TupleValue(name)` and a pair as `(name ++ "l", name ++ "r")`; names
inside extend `name`. -/
private def convert (s : SourceSpan) (toNative : Bool) (name : String) :
    UnitConversion → Expr → (Expr → Statement) → Statement
  | .identity, e, k => k e
  | .wrap inner, e, k =>
    if toNative then matchOne s e (unwrap s name) (convert s toNative (name ++ "w") inner (ident s name) k)
    else convert s toNative (name ++ "w") inner e fun x => k (tupleValue s x)
  | .product left right, e, k =>
    matchOne s e (productPattern s [binder s (name ++ "l"), binder s (name ++ "r")])
      (convert s toNative (name ++ "l") left (ident s (name ++ "l")) fun x =>
        convert s toNative (name ++ "r") right (ident s (name ++ "r")) fun y => k (productExpr s [x, y]))
  | .rewrap inner, e, k =>
    matchOne s e (unwrap s name) (convert s toNative (name ++ "w") inner (ident s name) fun x =>
      k (tupleValue s x))

/-- `k` given each of `es` converted by its conversion back to its wire type. -/
private def convertAll (s : SourceSpan) : List (UnitConversion × String) → List Expr →
    (List Expr → Statement) → Statement
  | [], acc, k => k acc.reverse
  | (c, n) :: rest, acc, k =>
    convert s false n c (ident s n) fun e => convertAll s rest (e :: acc) k

/-- The Rust compiler's adapter: each argument `$abi{i}` is converted to the method's type, a
wrapped one matched as `TupleValue($field{i})`, the first one outermost; the method is called; a
sole converted result is returned converted, and several results are matched as `$result{i}` and
returned each converted. -/
def adapterBody (s : SourceSpan) (method : String) (plan : AdapterPlan) : Block :=
  let finish : Expr → Statement := fun value =>
    if plan.results.all (·.isIdentity) then ret value else
    match plan.results with
    | [c] => convert s false "$result0" c value (ret ·)
    | results =>
      let names := results.zipIdx.map fun (_, i) => "$result" ++ toString i
      matchOne s value (productPattern s (names.map (binder s)))
        (convertAll s (results.zip names) [] fun es => ret (productExpr s es))
  let rec args : List (UnitConversion × Nat) → List Expr → Statement
    | [], acc => finish (call s method acc.reverse)
    | (c, i) :: rest, acc =>
      let name := (if c matches .wrap _ then "$field" else "$value") ++ toString i
      convert s true name c (ident s ("$abi" ++ toString i)) fun e => args rest (e :: acc)
  ⟨s, [args plan.arguments.zipIdx []]⟩

end Solcore.Frontend.Prepared.Contract
