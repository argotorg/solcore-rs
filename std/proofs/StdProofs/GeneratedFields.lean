import StdProofs.DispatchSignatures
import Solcore.Prove.Project.Entry.Prepare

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
open Tactic (implEvidence evidenceDictionary)
open Project.Entry (field)

/-- `MethodFields` of a project type `X` through its generated impl, from the representation's
`MethodFields` package `rep`. -/
syntax "solcore_fields_generated " ident ident (" at " term)? " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_fields_generated $x $rep $[at $types]? as $name $[in $base]?) => do
    let base := base.getD (mkIdent ``Sol.Std.program)
    let types ← match types with
      | some ts => pure ts
      | none => `([])
    let impl := field x `«impl#MethodFields»
    let r := field rep `member
    let member := field name `member
    elabCommand (← `(def $(field name `bytes) : Evm.Bytes := $(field rep `bytes)))
    elabCommand (← `(solcore_data $member : TraitEvidence := implEvidence $(field impl `signature) $types [$r]))
    elabCommand (← `(solcore_derive $(field impl `methodFields.definition) as $name in $base
        at $types with evidenceDictionary [$r]
      | (proxy : Value) => [proxy] yields (.ok (.string $(field name `bytes))) leaving id))

end Solcore.Prove.StdLaws
