import Solcore.Prove.Load.Library

/-!
# Loading SAIL documents: the prelude

The prelude is a library of the loader's own, which every loaded program extends. It holds
what solcore-rs has as builtins and the semantics does not need as builtins:

* `sum<a, b>` with the constructors `inl(a)` and `inr(b)`, an ordinary data type;
* `Str<self>` with the conversion method `fromString(string) -> self`;
* `invokable<self; args, ret>` with the one method `invoke(self, args) -> ret`, and one impl
  for each number of parameters from 0 to `invokableBound`. The impl at `n` has the head
  `invokable<fn(a1, …, an) -> r; A, r>`, where `A` is the argument type as solcore-rs packs
  it (unit, `a1`, or right-nested pairs), and its `invoke` takes `args` apart by one pattern
  and calls `self` at its `n` arguments.

It is written here as a SAIL document and read by `readLibrary` as any other, so its signatures
and bodies pass the same checks. The impls' heads overlap as types; evidence names its impl,
and the reader picks the impl of a function type by the number of its parameters.
-/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json toJson)

namespace PreludeDocument

def object (fields : List (String × Json)) : Json := Json.mkObj fields

def array (items : List Json) : Json := .arr items.toArray

def typeVariable (index : Nat) : Json := object [("var", toJson index)]

def unit : Json := object [("builtin", "unit")]

def functionType (parameters : List Json) (result : Json) : Json :=
  object [("fn", object [("params", array parameters), ("ret", result)])]

/-- The type of the one argument that stands for a call's arguments. -/
def packed : List Json → Json
  | [] => unit
  | [type] => type
  | type :: rest => object [("pair", array [type, packed rest])]

/-- The pattern that takes a packed argument apart: the local `first` for the first type, the
next local for the next. -/
def packedPattern : Nat → List Json → Json
  | _, [] => object [("k", "wild"), ("ty", unit)]
  | first, [type] =>
      object [("k", "var"), ("local", toJson first), ("name", s!"x{first}"), ("ty", type)]
  | first, type :: rest =>
      object [("k", "builtinCtor"), ("name", "pair"),
        ("args", array [
          object [("k", "var"), ("local", toJson first), ("name", s!"x{first}"), ("ty", type)],
          packedPattern (first + 1) rest]),
        ("ty", packed (type :: rest))]

def sum : Json :=
  object [("name", sumName), ("typeParams", array ["a", "b"]), ("derives", array []),
    ("ctors", array [
      object [("name", "inl"), ("fields", array [typeVariable 0])],
      object [("name", "inr"), ("fields", array [typeVariable 1])]])]

def invokable : Json :=
  object [("name", invokableName), ("typeParams", array ["self", "args", "ret"]),
    ("head", object [("trait", invokableName), ("main", typeVariable 0),
      ("args", array [typeVariable 1, typeVariable 2])]),
    ("supers", array []),
    ("methods", array [
      object [("name", "invoke"), ("typeParams", array []), ("preds", array []),
        ("params", array [
          object [("name", "self"), ("ty", typeVariable 0)],
          object [("name", "args"), ("ty", typeVariable 1)]]),
        ("ret", typeVariable 2)]])]

/-- The dictionary method for the writer's builtin `Str<Self>`. -/
def strTrait : Json :=
  json% {name: $(strName), typeParams: ["self"],
    head: {trait: $(strName), main: {var: 0}, args: []}, supers: [],
    methods: [{name: "fromString", typeParams: [], preds: [],
      params: [{name: "s", ty: {builtin: "string"}}], ret: {var: 0}}]}

/-- The type parameters of the impl at `count` parameters: one for each, then the result. -/
def typeParameters (count : Nat) : Json :=
  array ((List.range count).map (fun index => Json.str s!"a{index + 1}") ++ [Json.str "r"])

def invokeName (count : Nat) : String := invokableImplName count ++ ".invoke"

def implementation (count : Nat) : Json :=
  let parameters := (List.range count).map typeVariable
  object [("name", invokableImplName count), ("typeParams", typeParameters count),
    ("preds", array []),
    ("head", object [("trait", invokableName),
      ("main", functionType parameters (typeVariable count)),
      ("args", array [packed parameters, typeVariable count])]),
    ("default", false),
    ("methods", array [object [("method", "invoke"), ("function", invokeName count)]])]

/-- `invoke` of the impl at `count` parameters: `return self(x1, …, xn)`, the `x`s taken out
of `args`. -/
def invoke (count : Nat) : Json :=
  let parameters := (List.range count).map typeVariable
  let result := typeVariable count
  let selfType := functionType parameters result
  let self := object [("k", "param"), ("index", toJson 0), ("name", "self"), ("ty", selfType)]
  let args := object [("k", "param"), ("index", toJson 1), ("name", "args"),
    ("ty", packed parameters)]
  let returns (arguments : List Json) : Json :=
    object [("k", "return"), ("value",
      object [("k", "call"), ("callee", self), ("args", array arguments), ("ty", result)])]
  let locals := (List.range count).map fun index =>
    object [("k", "local"), ("local", toJson index), ("name", s!"x{index}"),
      ("ty", typeVariable index)]
  let body : List Json :=
    match count with
    | 0 => [returns []]
    | 1 => [returns [args]]
    | _ => [object [("k", "match"), ("scrutinees", array [args]),
        ("arms", array [object [("pats", array [packedPattern 0 parameters]),
          ("body", array [returns locals])]])]]
  object [("name", invokeName count), ("typeParams", typeParameters count),
    ("preds", array []),
    ("params", array [
      object [("name", "self"), ("ty", selfType), ("comptime", false)],
      object [("name", "args"), ("ty", packed parameters), ("comptime", false)]]),
    ("ret", result), ("body", array body)]

end PreludeDocument

/-- What stands for the prelude's hash; no document states it. -/
def preludeHash : String := "solcore-lean prelude 1"

/-- The prelude as a SAIL document. -/
def preludeDocument : Json :=
  let counts := List.range (invokableBound + 1)
  PreludeDocument.object [("format", "solcore.sail/1"), ("library", preludeName),
    ("compiler", "solcore-lean"), ("hash", preludeHash),
    ("sources", PreludeDocument.array []), ("depends", PreludeDocument.array []),
    ("adts", PreludeDocument.array [PreludeDocument.sum]),
    ("traits", PreludeDocument.array [PreludeDocument.invokable, PreludeDocument.strTrait]),
    ("impls", PreludeDocument.array (counts.map PreludeDocument.implementation)),
    ("functions", PreludeDocument.array (counts.map PreludeDocument.invoke)),
    ("contracts", PreludeDocument.array [])]

/-- The prelude, read. -/
def readPrelude : D Library := readLibrary none preludeDocument

end Solcore.Prove.Load
