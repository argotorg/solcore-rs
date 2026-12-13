import StdProofs.DispatchSignatures
import StdProofs.Layout
import StdProofs.ABI.TupleValueDispatch

/-! The compiler's dispatch adapters. When a public method's parameters are not all ABI types, the
compiler gives dispatch the function `<contract>.$solcore$dispatch$adapter$<method>`, whose
parameters are the wire types: a tuple parameter `t` arrives as `TupleValue<t>`. The adapter
unpacks each `TupleValue(x)` to `x` and returns the method's result on the unpacked arguments.

`solcore_dispatch_adapter C.contract "m" as L` (in the program of `C`'s library, or `in B`)
prepares the adapter (`L`) and the method (`L.Method`; `using M` names a label that already prepares
it) and states, for any argument values `v₀ … vₙ`:

- `L.law`: the adapter's outcome on the wire arguments (`vᵢ`, or `TupleValue(vᵢ)` where the
  parameter is a `TupleValue<t>`) is the method's outcome on `v₀ … vₙ`, whatever that outcome is.
- `L.call`: the same at the adapter's global function, the form a dispatch row calls and
  `solcore_entry_frame` takes.
- `L.returns` and `L.reverts`: the same as a `Returns` or `Reverts` of the adapter, from the
  method's outcome at every caller's cells (the form a method's run proves).

When the method returns a tuple `t`, the adapter returns `TupleValue(r)`: the adapter's outcome is
the method's with its result `r` wrapped (`Except.map (tupleValue t)`), and `L.returns` returns
`tupleValue t v`.

So a theorem about a method lifts to the adapter that dispatch calls, without running the method
again. The command takes the adapters whose parameters are a method's own type or a `TupleValue` of
it; it fails on any other shape. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Elab Command Meta
open Project.Entry (field)
open Frontend SourceSemantics Dynamic Eval

private def termOf (e : Expr) : CommandElabM Term := liftTermElabM do
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.notation false) (PrettyPrinter.delab e)

/-- The content type `t` of a `TupleValue<t>` parameter, or `none` for a parameter passed as is. -/
private def tupleValueContent? (ty : Expr) : MetaM (Option Expr) := do
  let_expr TypeSystem.Ty.application f t := ty | return none
  let tv := mkApp (mkConst ``TypeSystem.Ty.constructor)
    (mkApp (mkConst ``TypeSystem.TypeConstructorId.declaration) (mkConst ``Sol.Std.dispatch.TupleValue.id))
  if ← isDefEq f tv then return some t else return none

syntax "solcore_dispatch_adapter " ident str (" using " ident)? " as " ident (" in " ident)? : command

elab_rules : command
  | `(solcore_dispatch_adapter $contract:ident $method:str $[using $prepared]? as $label:ident $[in $base]?) => do
    let owner := contract.getId.getPrefix
    let adapterName := owner ++ Name.mkSimple ("$solcore$dispatch$adapter$" ++ method.getString)
    let base ← match base with
      | some b => pure b
      | none =>
        let libraries := (Load.libraries.getState (← getEnv)).filter (·.namespaceName.isPrefixOf owner)
        let some lib := libraries.toList.mergeSort (fun a b => b.namespaceName.isPrefixOf a.namespaceName) |>.head?
          | throwErrorAt contract "no loaded library owns {contract}"
        pure (mkCIdent lib.program)
    let adapter := mkIdentFrom contract (adapterName ++ `definition)
    unless (← getEnv).contains (adapterName ++ `definition) do
      throwErrorAt method "{contract} has no dispatch adapter for {method}: dispatch calls the method itself"
    let sig := mkIdentFrom contract (adapterName ++ `signature)
    let params ← loadedList (← `(($sig).parameters.map (·.type)))
    let results ← loadedList (← `(($sig).returnTypes))
    -- A tuple result the adapter wraps as `TupleValue(r)`: its content type.
    let wrapped ← match results.toList with
      | [r] => liftTermElabM (tupleValueContent? r)
      | _ => pure none
    let wrapped ← wrapped.mapM fun t => termOf t
    let methodLabel ← match prepared with
      | some m => pure m
      | none => do
        let m := field label `Method
        elabCommand (← `(solcore_prepare $contract:ident [$method] as $m in $base))
        pure m
    elabCommand (← `(solcore_prepare $adapter:ident as $label in $base))
    let vs := (List.range params.size).toArray.map fun i => mkIdent (Name.mkSimple s!"v{i}")
    let mut wire : Array Term := #[]
    for (ty, v) in params.zip vs do
      match ← liftTermElabM (tupleValueContent? ty) with
      | some t => wire := wire.push (← `(tupleValue $(← termOf t) $v))
      | none => wire := wire.push v
    let binders ← vs.mapM fun v => `(bracketedBinder| ($v : Value))
    let methodCall ← `(invokeBody p ($(field methodLabel `body) p) $(field methodLabel `evidence) [$vs,*])
    let adapterCall ← `(invokeBody p ($(field label `body) p) $(field label `evidence) [$wire,*])
    -- The adapter's outcome: the method's, its result wrapped when the adapter wraps it.
    let outcome ← match wrapped with
      | some t => `(Except.map (tupleValue $t) r)
      | none => `(r)
    let value ← match wrapped with
      | some t => `(tupleValue $t v)
      | none => `(v)
    elabCommand (← `(theorem $(field label `law) {p : Program} (ext : Program.Extends $base p) $binders*
        (h : Heap) (r : Except Stop Value) (σ : Evm.State)
        (method : ∀ cells : List Cell, CallOutcome $methodCall ⟨cells, h.evm⟩ r σ) :
        CallOutcome $adapterCall h $outcome σ := by
      have call (cells : List Cell) :
          CallOutcome (applyFunction p $(field methodLabel `instantiation) $(field methodLabel `evidence) [$vs,*])
            ⟨cells, h.evm⟩ r σ := by
        rw [applyFunction_of_instance ($(field methodLabel `instance_eq) p ext)]
        exact method cells
      -- The method's result is passed on, a value returned and a stop propagated.
      rcases r with stop | value <;> solcore_run $label:ident [tupleValue, Except.map]))
    elabCommand (← `(theorem $(field label `call) {p : Program} (ext : Program.Extends $base p) $binders*
        (h : Heap) (r : Except Stop Value) (σ : Evm.State)
        (method : ∀ cells : List Cell, CallOutcome $methodCall ⟨cells, h.evm⟩ r σ) :
        CallOutcome (applyFunction p $(field label `instantiation) $(field label `evidence) [$wire,*]) h $outcome σ := by
      rw [applyFunction_of_instance ($(field label `instance_eq) p ext)]
      exact $(field label `law) ext $vs* h r σ method))
    elabCommand (← `(theorem $(field label `returns) {p : Program} (ext : Program.Extends $base p) $binders*
        (s : Evm.State) (v : Value) (σ : Evm.State)
        (method : ∀ cells : List Cell, CallOutcome $methodCall ⟨cells, s⟩ (.ok v) σ) :
        Returns p ($(field label `body) p) $(field label `evidence) [$wire,*] s $value σ := by
      apply returns_of_outcome
      intro h start
      subst start
      exact ⟨_, $(field label `law) ext $vs* h (.ok v) σ method, rfl⟩))
    elabCommand (← `(theorem $(field label `reverts) {p : Program} (ext : Program.Extends $base p) $binders*
        (s : Evm.State) (reason : SemanticFault) (data : Evm.Bytes) (σ : Evm.State)
        (bytes : revertData? reason = some data)
        (method : ∀ cells : List Cell, CallOutcome $methodCall ⟨cells, s⟩ (.error (.fault reason)) σ) :
        Reverts p ($(field label `body) p) $(field label `evidence) [$wire,*] s data := by
      apply reverts_of_found_fault
      intro h start
      subst start
      exact ⟨reason, _, $(field label `law) ext $vs* h (.error (.fault reason)) σ method, bytes⟩))

end Solcore.Prove.StdLaws.Entry
