import Solcore.Prove.Eval
import Solcore.SourceSemantics.CaptureBinders

/-!
# Sites: each node of a body with the binders in scope there

`sites source` lists a body's nodes in source order, each with the binders in scope at it after
the parameters, in declaration order: a `let` adds its binder to the statements after it, a `for`
header's `let` to the loop, a match arm's pattern binders to the arm's body, a lambda's
parameters to its body. `solcore_prepare`, `solcore_loop` and `solcore_trace` read a body's checks
at these contexts.

`instantiate sig types` is a function's instantiation at type arguments, as a direct call's
resolution and `solcore_prepare … at types` state it.
-/

namespace Solcore.Prove.Tactic

open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- Each occurrence with the binders in scope after the parameters, in declaration order. -/
abbrev Site := NodeId × List TypedBinder

private def statements (source : TypedSource) (locals : List TypedBinder) :
    List StatementId → List Site
  | [] => []
  | id :: ids =>
    let next := match source.nodes[id.occurrence.index]? with
      | some (.statement { form := .letDecl binder _, .. }) => locals ++ [binder]
      | _ => locals
    (.statement id, locals) :: statements source next ids

private def items (locals : List TypedBinder) : List ForItemForm → List Site
  | [] => []
  | item :: rest =>
    let next := match item with
      | .letDecl binder _ => locals ++ [binder]
      | _ => locals
    item.references.map (·, locals) ++ items next rest

private def children (src : TypedSource) (locals : List TypedBinder) : Node → List Site
  | .statement s => match s.form with
    | .ifThen cond yes no =>
      (.expression cond, locals) :: (statements src locals yes ++ statements src locals (no.getD []))
    | .block body => statements src locals body
    | .whileLoop cond body => (.expression cond, locals) :: statements src locals body
    | .forLoop init cond post body =>
      let loop := locals ++ CaptureBinders.forBinders init
      items locals init ++ [(.expression cond, loop)] ++ items loop post ++ statements src loop body
    | .matchWith m =>
      (.expression m.scrutinee, locals) :: (m.cases.flatMap (fun arm =>
        statements src (locals ++ CaptureBinders.patternBinders arm.pattern) arm.body) ++
        statements src locals (m.defaultBody.getD []))
    | form => form.references.map (·, locals)
  | .expression e => match e.form with
    -- A direct call checks its callee at the call site, using that site's evidence.
    | .call _ args (.declaration _) => args.map (fun id => (.expression id, locals))
    | .lambda params _ body => statements src (locals ++ params) body
    | form => form.references.map (·, locals)

/-- The loader has checked the graph, so a path has at most as many nodes as the table. The
table itself is the fuel: `whnf` would count a `Nat` fuel, the table's length, with one nested
call per node. -/
def sites (source : TypedSource) : List Site :=
  let rec visit : List Node → Site → List Site
    | [], _ => []
    | _ :: fuel, site =>
      let node := source.nodes[site.1.occurrenceId.index]?
      site :: (node.toList.flatMap fun n => (children source site.2 n).flatMap (visit fuel))
  (statements source [] ((statementRoots? source.roots).getD [])).flatMap (visit source.nodes)

/-- Layout shared by a function declaration and all calls at these type arguments. -/
def instantiate (sig : ProgramFunctionSignature) (types : List TypeSystem.Ty) :
    DeclarationInstantiation :=
  let subst : TypeSystem.ParameterSubstitution := sig.scheme.parameters.zip types
  { declaration := sig.id, parameterSubstitution := subst, type := subst.apply sig.scheme.body
    predicates := sig.scheme.predicates.map (ProgramPredicate.applyParameters subst)
    parameterComptime := sig.parameterComptime, returnComptime := sig.returnComptime }

end Solcore.Prove.Tactic
