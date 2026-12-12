import StdProofs.Generic
import Solcore.Prove.Tactic.Trace

/-! `Generic` of dispatch's data types `TupleValue`, `Contract`, `Method` and `Fallback` at every type
argument: `from` gives the constructor's fields nested in pairs to the right, `to` the value from
them. Each law is one `solcore_trace`; its premises are the static checks the evaluator makes on
the body's inputs (`InputsAdmitted`), its pattern's binders (`BindersAdmitted`) and the
constructor it builds (`ConstructorAdmitted`), each `rfl` at closed types over any extension of
std. `DispatchSignatures` imports this file. -/

namespace Solcore.Prove.StdLaws
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

/-- A pattern's binders are admitted after the body's inputs, as `InputsAdmitted` for its inputs. -/
abbrev BindersAdmitted (body : BodyInstance) (binders : List TypedBinder) :=
  extendBinders? body.source.owner (inputContext body) binders =
    some (binders.foldl (fun ctx b => ctx.withLocal b.id b.scheme b.schemeRequirements) (inputContext body))

/-- A constructor is admitted where a pattern's binders are, as the evaluator checks it there. -/
abbrev ConstructorAdmitted (body : BodyInstance) (binders : List TypedBinder) (ctor : DataConstructorInstantiation) :=
  constructorInstantiationValid
    (binders.foldl (fun ctx b => ctx.withLocal b.id b.scheme b.schemeRequirements) (inputContext body)) ctor = true

local notation "tvImpl" => Sol.Std.dispatch.TupleValue.«impl#Generic».id

-- The binder `f0 : t` of `TupleValue`'s generic conversions.
solcore_data tupleFields : TypeSystem.Ty → List TypedBinder := fun t =>
  [{ id := ⟨tvImpl, 1⟩, name := "f0", scheme := .mono t }]

solcore_data tupleFromBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.TupleValue.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«from».signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«from».definition⟩ [(⟨tvImpl, 0⟩, t)]

-- The value `TupleValue(v)` at `TupleValue<t>`.
solcore_data tupleValue : TypeSystem.Ty → Value → Value := fun t v =>
  .constructed ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    .application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t⟩ [v]

/-- `TupleValue`'s `Generic.from` at every type: its field. -/
theorem tupleFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (tupleFromBody p t)) (fields : BindersAdmitted (tupleFromBody p t) (tupleFields t))
    (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleFromBody p t) [] [tupleValue t v]) h (.ok v) h.evm := by
  solcore_trace [tupleValue]

solcore_data tupleToBody : Program → TypeSystem.Ty → BodyInstance := fun p t =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.TupleValue.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«to».signature,
      Sol.Std.dispatch.TupleValue.«impl#Generic».«to».definition⟩ [(⟨tvImpl, 0⟩, t)]

-- `TupleValue`'s constructor at `TupleValue<t>`.
solcore_data tupleConstructor : TypeSystem.Ty → DataConstructorInstantiation := fun t =>
  ⟨⟨Sol.Std.dispatch.TupleValue.id, 0⟩, [(⟨Sol.Std.dispatch.TupleValue.id, 0⟩, t)], [t],
    .application (.constructor (.declaration Sol.Std.dispatch.TupleValue.id)) t⟩

/-- `TupleValue`'s `Generic.to` at every type: the value holding its argument. -/
theorem tupleTo_law {p : Program} (ext : Sol.Std.program.Extends p) (t : TypeSystem.Ty)
    (valid : InputsAdmitted (tupleToBody p t)) (fields : BindersAdmitted (tupleToBody p t) (tupleFields t))
    (ctorValid : ConstructorAdmitted (tupleToBody p t) (tupleFields t) (tupleConstructor t))
    (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleToBody p t) [] [v]) h (.ok (tupleValue t v)) h.evm := by
  solcore_trace [tupleValue]

example {p : Program} (ext : Sol.Std.program.Extends p) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleFromBody p uintTy) [] [tupleValue uintTy v]) h (.ok v) h.evm :=
  by obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact tupleFrom_law ext uintTy rfl rfl v h
example {p : Program} (ext : Sol.Std.program.Extends p) (v : Value) (h : Heap) :
    CallOutcome (invokeBody p (tupleToBody p uintTy) [] [v]) h (.ok (tupleValue uintTy v)) h.evm :=
  by obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact tupleTo_law ext uintTy rfl rfl rfl v h

-- `Contract`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data contractConstructor : TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b =>
  ⟨⟨Sol.Std.dispatch.Contract.id, 0⟩, [(⟨Sol.Std.dispatch.Contract.id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.id, 1⟩, b)], [a, b], (.application (.application (.constructor (.declaration Sol.Std.dispatch.Contract.id)) a) b)⟩
solcore_data contractValue : TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value := fun a b v0 v1 =>
  .constructed (contractConstructor a b) [v0, v1]
solcore_data contractFields : TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b =>
  [{ id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono a }, { id := ⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono b }]

solcore_data contractFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Contract.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, b)]

/-- `Contract`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem contractFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty)
    (valid : InputsAdmitted (contractFromBody p a b)) (fields : BindersAdmitted (contractFromBody p a b) (contractFields a b))
    (v0 v1 : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractFromBody p a b) [] [contractValue a b v0 v1]) h (.ok (.product v0 v1)) h.evm := by
  solcore_trace [contractValue, contractConstructor]

solcore_data contractToBody : Program → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Contract.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Contract.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Contract.«impl#Generic».id, 1⟩, b)]

/-- `Contract`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem contractTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty)
    (valid : InputsAdmitted (contractToBody p a b)) (fields : BindersAdmitted (contractToBody p a b) (contractFields a b))
    (built : ConstructorAdmitted (contractToBody p a b) (contractFields a b) (contractConstructor a b))
    (v0 v1 : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractToBody p a b) [] [(.product v0 v1)]) h (.ok (contractValue a b v0 v1)) h.evm := by
  solcore_trace [contractValue, contractConstructor]

-- `Method`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data methodConstructor : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b c d e =>
  ⟨⟨Sol.Std.dispatch.Method.id, 0⟩, [(⟨Sol.Std.dispatch.Method.id, 0⟩, a), (⟨Sol.Std.dispatch.Method.id, 1⟩, b), (⟨Sol.Std.dispatch.Method.id, 2⟩, c), (⟨Sol.Std.dispatch.Method.id, 3⟩, d), (⟨Sol.Std.dispatch.Method.id, 4⟩, e)], [(.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d), e], (.application (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Method.id)) a) b) c) d) e)⟩
solcore_data methodValue : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value → Value → Value → Value := fun a b c d e v0 v1 v2 v3 v4 =>
  .constructed (methodConstructor a b c d e) [v0, v1, v2, v3, v4]
solcore_data methodFields : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b c d e =>
  [{ id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) d) }, { id := ⟨Sol.Std.dispatch.Method.«impl#Generic».id, 5⟩, name := "f4", scheme := .mono e }]

solcore_data methodFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d e =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Method.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Method.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Method.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, d), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, e)]

/-- `Method`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem methodFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty) (e : TypeSystem.Ty)
    (valid : InputsAdmitted (methodFromBody p a b c d e)) (fields : BindersAdmitted (methodFromBody p a b c d e) (methodFields a b c d e))
    (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    CallOutcome (invokeBody p (methodFromBody p a b c d e) [] [methodValue a b c d e v0 v1 v2 v3 v4]) h (.ok (.product v0 (.product v1 (.product v2 (.product v3 v4))))) h.evm := by
  solcore_trace [methodValue, methodConstructor]

solcore_data methodToBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d e =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Method.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Method.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Method.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Method.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 3⟩, d), (⟨Sol.Std.dispatch.Method.«impl#Generic».id, 4⟩, e)]

/-- `Method`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem methodTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty) (e : TypeSystem.Ty)
    (valid : InputsAdmitted (methodToBody p a b c d e)) (fields : BindersAdmitted (methodToBody p a b c d e) (methodFields a b c d e))
    (built : ConstructorAdmitted (methodToBody p a b c d e) (methodFields a b c d e) (methodConstructor a b c d e))
    (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    CallOutcome (invokeBody p (methodToBody p a b c d e) [] [(.product v0 (.product v1 (.product v2 (.product v3 v4))))]) h (.ok (methodValue a b c d e v0 v1 v2 v3 v4)) h.evm := by
  solcore_trace [methodValue, methodConstructor]

-- `Fallback`'s constructor at its type arguments, its value from its fields, and the binders
-- `f0`, … of its generic conversions.
solcore_data fallbackConstructor : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → DataConstructorInstantiation := fun a b c d =>
  ⟨⟨Sol.Std.dispatch.Fallback.id, 0⟩, [(⟨Sol.Std.dispatch.Fallback.id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.id, 3⟩, d)], [(.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b), (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c), d], (.application (.application (.application (.application (.constructor (.declaration Sol.Std.dispatch.Fallback.id)) a) b) c) d)⟩
solcore_data fallbackValue : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → Value → Value → Value → Value → Value := fun a b c d v0 v1 v2 v3 =>
  .constructed (fallbackConstructor a b c d) [v0, v1, v2, v3]
solcore_data fallbackFields : TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → List TypedBinder := fun a b c d =>
  [{ id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, name := "f0", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) a) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, name := "f1", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) b) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, name := "f2", scheme := .mono (.application (.constructor (.declaration Sol.Std.std.Proxy.id)) c) }, { id := ⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 4⟩, name := "f3", scheme := .mono d }]

solcore_data fallbackFromBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Fallback.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«from».signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«from».definition⟩ [(⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, d)]

/-- `Fallback`'s `Generic.from` at every type argument: its fields nested in pairs to the right. -/
theorem fallbackFrom_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty)
    (valid : InputsAdmitted (fallbackFromBody p a b c d)) (fields : BindersAdmitted (fallbackFromBody p a b c d) (fallbackFields a b c d))
    (v0 v1 v2 v3 : Value) (h : Heap) :
    CallOutcome (invokeBody p (fallbackFromBody p a b c d) [] [fallbackValue a b c d v0 v1 v2 v3]) h (.ok (.product v0 (.product v1 (.product v2 v3)))) h.evm := by
  solcore_trace [fallbackValue, fallbackConstructor]

solcore_data fallbackToBody : Program → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → TypeSystem.Ty → BodyInstance := fun p a b c d =>
  methodBodyInstance p
    ⟨Sol.Std.dispatch.Fallback.«impl#Generic».signature, Sol.Std.Generic.Generic.signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«to».signature,
      Sol.Std.dispatch.Fallback.«impl#Generic».«to».definition⟩ [(⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 0⟩, a), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 1⟩, b), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 2⟩, c), (⟨Sol.Std.dispatch.Fallback.«impl#Generic».id, 3⟩, d)]

/-- `Fallback`'s `Generic.to` at every type argument: the value from its fields nested in pairs. -/
theorem fallbackTo_law {p : Program} (ext : Sol.Std.program.Extends p) (a : TypeSystem.Ty) (b : TypeSystem.Ty) (c : TypeSystem.Ty) (d : TypeSystem.Ty)
    (valid : InputsAdmitted (fallbackToBody p a b c d)) (fields : BindersAdmitted (fallbackToBody p a b c d) (fallbackFields a b c d))
    (built : ConstructorAdmitted (fallbackToBody p a b c d) (fallbackFields a b c d) (fallbackConstructor a b c d))
    (v0 v1 v2 v3 : Value) (h : Heap) :
    CallOutcome (invokeBody p (fallbackToBody p a b c d) [] [(.product v0 (.product v1 (.product v2 v3)))]) h (.ok (fallbackValue a b c d v0 v1 v2 v3)) h.evm := by
  solcore_trace [fallbackValue, fallbackConstructor]

example {p : Program} (ext : Sol.Std.program.Extends p) (m f : Value) (h : Heap) :
    CallOutcome (invokeBody p (contractToBody p uintTy .bool) [] [.product m f]) h
      (.ok (contractValue uintTy .bool m f)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact contractTo_law ext uintTy .bool rfl rfl rfl m f h
example {p : Program} (ext : Sol.Std.program.Extends p) (v0 v1 v2 v3 v4 : Value) (h : Heap) :
    let args := [.bool, TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], uintTy, .bool, .function uintTy .bool]
    CallOutcome (invokeBody p (methodFromBody p args[0] args[1] args[2] args[3] args[4]) []
      [methodValue args[0] args[1] args[2] args[3] args[4] v0 v1 v2 v3 v4]) h
      (.ok (.product v0 (.product v1 (.product v2 (.product v3 v4))))) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact methodFrom_law ext _ _ _ _ _ rfl rfl v0 v1 v2 v3 v4 h
example {p : Program} (ext : Sol.Std.program.Extends p) (v0 v1 v2 v3 : Value) (h : Heap) :
    let args := [TypeSystem.Ty.nominal Sol.Std.dispatch.NonPayable.id [], .unit, .unit, .function .unit .unit]
    CallOutcome (invokeBody p (fallbackToBody p args[0] args[1] args[2] args[3]) []
      [.product v0 (.product v1 (.product v2 v3))]) h (.ok (fallbackValue args[0] args[1] args[2] args[3] v0 v1 v2 v3)) h.evm := by
  obtain ⟨tail, rfl⟩ := Tactic.exists_tail ext; exact fallbackTo_law ext _ _ _ _ rfl rfl rfl v0 v1 v2 v3 h

end Solcore.Prove.StdLaws
