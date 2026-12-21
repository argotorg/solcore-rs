import StdProofs
open Lean Elab Command

/-! Prints, as JSON, which of std's bodies have a law in std's proofs, and the laws.

A law is a theorem declared in a `StdProofs` module whose conclusion, under its binders and
`let`s, is an outcome of `Solcore.Prove` (`CallOutcome`, `Returns`, `Reverts`, `EntryReturns`, …).
Its bodies are the `Sol.Std.….definition` constants its conclusion reaches through the definitions
of std's proofs (prepared labels such as `UintAdd.body`), or their `.id`; a body that only a
premise names does not count. The helper equations that
`solcore_prepare` generates conclude with `Eq` and do not count. `scripts/std-coverage.py` reads
the output; `scripts/check-proofs.sh` runs both in std's proofs. -/

namespace StdCoverage

def inStdProofs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`StdProofs).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => false

/-- `Sol.Std.….definition`, or `Sol.Std.….id` of a name that has a definition (a function, not a
type), as a prepared label's instantiation names its function. -/
def isBody (env : Environment) (n : Name) : Bool :=
  (`Sol.Std).isPrefixOf n && match n with
    | .str _ "definition" => true
    | .str f "id" => env.contains (f.str "definition")
    | _ => false

/-- The bodies a statement reaches, following definitions of std's proofs `depth` levels down. -/
partial def bodies (env : Environment) (roots : Array Name) (depth : Nat) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := roots.map (·, depth)
  while h : todo.size > 0 do
    let (n, d) := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isBody env n then
      found := found.insert n
      continue
    if d == 0 || !inStdProofs env n then continue
    match env.find? n with
    | some (.defnInfo v) =>
      for c in v.value.getUsedConstants do todo := todo.push (c, d - 1)
    | _ => pure ()
  return found

/-- A statement without its leading `let`s. -/
partial def stripLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | e => e

/-- The head of a statement's conclusion, under its binders and `let`s. -/
def conclusionHead (type : Expr) : MetaM (Option Name) :=
  Meta.forallTelescope type fun _ body => pure (stripLets body).getAppFn.constName?

/-- The constants of a statement's conclusion, under its binders and `let`s. -/
def conclusionConstants (type : Expr) : MetaM (Array Name) :=
  Meta.forallTelescope type fun _ body => pure (stripLets body).getUsedConstants

def isOutcome (head : Option Name) : Bool :=
  match head with
  | some h => (`Solcore.Prove).isPrefixOf h
  | none => false

def bodyName (n : Name) : String :=
  ".".intercalate (n.components.drop 2 |>.dropLast |>.map (·.toString (escape := false)))

end StdCoverage

open StdCoverage in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut laws : Std.HashMap String (Array String) := {}
  for (n, ci) in env.constants.map₁.toArray do
    unless ci matches .thmInfo _ do continue
    if n.isInternalDetail || !inStdProofs env n then continue
    let found := bodies env (← liftCoreM <| Meta.MetaM.run' <| conclusionConstants ci.type) 4
    if found.isEmpty then continue
    unless isOutcome (← liftCoreM <| Meta.MetaM.run' <| conclusionHead ci.type) do continue
    for b in found.toList do
      let key := bodyName b
      laws := laws.insert key ((laws.getD key #[]).push n.toString)
  let json := Json.mkObj (laws.toList.map fun (k, v) => (k, toJson (v.qsort (· < ·))))
  IO.println json.compress
