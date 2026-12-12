import StdProofs.DispatchSignatures

/-! `MethodFields` of a project type through the SAIL writer's generated impl
(`<X>.impl#MethodFields`, origin `DerivedMethodFields`). Its `methodFields` returns the
representation's spelling, `methodFields(Proxy<rep>)`, and its one premise is `rep`'s
`MethodFields` dictionary. `solcore_fields_generated X R at [ts] as N in <program>` gives the
package `N`: `N.bytes` is `R.bytes`, `N.member` the impl's evidence over `R.member`, and `N.law`
the body's law. The impl's type parameters are `X`'s, in order, so `ts` are the type's arguments
(none by default). `solcore_prepare_entry` builds these packages for a method argument of such a
type. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Frontend SourceInference SourceSemantics Dynamic Eval
open Tactic (discharge evidenceDictionary)

private def part (label : Ident) (suffix : Name) := mkIdentFrom label (label.getId ++ suffix)

/-- `MethodFields` of a project type `X` through its generated impl, from the representation's
`MethodFields` package `rep`. -/
syntax "solcore_fields_generated " ident ident (" at " term)? " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_generated $x $rep $[at $types]? as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let types ← match types with
      | some ts => pure ts
      | none => `([])
    let impl := part x `«impl#MethodFields»
    let r := part rep `member
    let member := part name `member
    elabCommand (← `(def $(part name `bytes) : Evm.Bytes := $(part rep `bytes)))
    elabCommand (← `(solcore_data $member : TraitEvidence := discharge $(part impl `signature) $types [$r]))
    elabCommand (← `(solcore_derive $(part impl `methodFields.definition) as $name in $base
        at $types with evidenceDictionary [$r]
      | (proxy : Value) => [proxy] yields (.ok (.string $(part name `bytes))) leaving id))

end Solcore.Prove.StdLaws
