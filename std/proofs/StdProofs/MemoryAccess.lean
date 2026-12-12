import StdProofs.Memory

/-! Member access through `MemberAccessProxy`: `memberAccessBase(MemberAccessProxy(y, z))` is `y`.
The proxy's type arguments are a project's (std builds none):
`solcore_member_access_base N at a, field, fieldType, storageType, offset` prepares the body as `N`
and proves its law `N.law` (`N_law` is a deprecated alias) by `solcore_run`; it runs below at
`uint256` in every place. -/

namespace Solcore.Prove.StdLaws
open Lean Elab Command
open Tactic Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word wordModulus)

-- `MemberAccessProxy(y, z)` at its types `a`, `field`, `fieldtype`, `offset`.
solcore_data memberProxy : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value :=
  fun a f ft o y z => .constructed ⟨⟨Sol.Std.std.MemberAccessProxy.id, 0⟩,
    [(⟨Sol.Std.std.MemberAccessProxy.id, 0⟩, a), (⟨Sol.Std.std.MemberAccessProxy.id, 1⟩, f),
      (⟨Sol.Std.std.MemberAccessProxy.id, 2⟩, ft), (⟨Sol.Std.std.MemberAccessProxy.id, 3⟩, o)], [a, f],
    TypeSystem.Ty.nominal Sol.Std.std.MemberAccessProxy.id [a, f, ft, o]⟩ [y, z]

syntax "solcore_member_access_base " ident " at " term "," term "," term "," term "," term : command

elab_rules : command
  | `(solcore_member_access_base $n:ident at $a, $f, $ft, $st, $o) => do
    let law := mkIdentFrom n (n.getId ++ `law)
    let inst := mkIdentFrom n (n.getId ++ `instantiation)
    elabCommand (← `(solcore_prepare Sol.Std.std.memberAccessBase.definition as $n at [$a, $f, $ft, $st, $o]))
    elabCommand (← `(
      /-- `memberAccessBase(MemberAccessProxy(y, z))` returns `y`. -/
      @[solcore_law] theorem $law {p : Program} (_ext : Sol.Std.program.Extends p) (y z : Value) (h : Heap) :
          CallOutcome (applyFunction p $inst [] [memberProxy $a $f $ft $o y z]) h (.ok y) h.evm := by
        solcore_run $n:ident [memberProxy]))
    deprecatedAlias (mkIdentFrom n (n.getId.appendAfter "_law")) law

solcore_member_access_base MemMemberBaseUint at uintTy, uintTy, uintTy, uintTy, uintTy

end Solcore.Prove.StdLaws
