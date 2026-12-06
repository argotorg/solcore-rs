import Comparison.State
import Comparison.CapturedLocal
import Solcore.Prove.Load.Body
import Solcore.Prove.Tactic.Outcome

open Lean Solcore Solcore.Frontend Solcore.Frontend.SourceInference Solcore.SourceSemantics
open Solcore.TypeSystem Solcore.Prove Solcore.SourceSemantics.Dynamic

namespace Comparison

deriving instance ToJson for Location, Evm.Halt, SemanticFault

abbrev Names := List (String × String)

inductive InputType where
  | word | bool | integer | string | unit
  | pair (left right : InputType)
  | nominal (name : String) (args : List InputType)
  deriving FromJson

inductive Argument where
  | word (value : Core.Word)
  | integer (value : Int)
  | bool (value : Bool)
  | unit
  | string (bytes : Evm.Bytes)
  | pair (left right : Argument)
  | ctor (typeName name : String) (args : List Argument)
  deriving FromJson

inductive Dictionary where
  | intWord | intInteger
  | impl (name : String) (types : List InputType) (premises : List Dictionary)
  deriving FromJson

structure Control where
  field : String
  key : Core.Word
  value : Core.Word
  deriving FromJson

structure Invocation where
  entry : String
  types : List InputType := []
  evidence : List Dictionary := []
  args : List Argument := []
  initial : StateInput := {}
  control : Option Control := none
  inspectCapturedRead : Option Bool := none
  deriving FromJson

private def qualified (ns : Names) (id : Resolved.DeclarationId) : Option String :=
  ns.lookup (idKey id)

private def findType (p : Program) (ns : Names) (name : String) :=
  p.signatures.dataTypes.find? fun d => qualified ns d.id == some name

private def typeOfInput (p : Program) (ns : Names) : InputType → Except String Ty
  | .word => pure .word
  | .bool => pure .bool
  | .integer => pure .integer
  | .string => pure .string
  | .unit => pure .unit
  | .pair a b => return .product (← typeOfInput p ns a) (← typeOfInput p ns b)
  | .nominal n args => do
    let some s := findType p ns n | throw s!"missing type {n}"
    unless args.length == s.parameters.length do throw s!"wrong arity of {n}"
    return Ty.nominal s.id (← args.mapM (typeOfInput p ns))

private def inputEvidence (p : Program) (ns : Names) : Dictionary → Except String TraitEvidence
  | .intWord => pure (.implementation (ProgramSignatures.builtinIntPredicate .word) (.builtin .intWord) [])
  | .intInteger => pure (.implementation (ProgramSignatures.builtinIntPredicate .integer) (.builtin .intInteger) [])
  | .impl n ts children => do
    let some i := p.signatures.implementations.find? (fun i => qualified ns i.id == some n)
      | throw s!"missing evidence {n}"
    let args ← ts.mapM (typeOfInput p ns)
    unless args.length == i.parameters.length do throw s!"wrong instantiation of {n}"
    let sub := i.parameters.zip args
    let premises ← children.mapM (inputEvidence p ns)
    unless premises.map (·.goal) == i.wherePredicates.map (ProgramPredicate.applyParameters sub) do
      throw s!"wrong ordered premises for {n}"
    return .implementation (ProgramPredicate.applyParameters sub i.head) (.declaration i.id) premises

private def inputValue (p : Program) (ns : Names) (a : Argument) (t : Ty) : Except String Value := do
  match a with
  | .word w => if t == .word then return .word w
  | .bool b => if t == .bool then return .bool b
  | .string bs => if t == .string then return .string bs
  | .unit => if t == .unit then return .unit
  | .integer n => if t == .integer then return .integer n
  | .pair a b =>
    if let .product l r := t then return .product (← inputValue p ns a l) (← inputValue p ns b r)
  | .ctor tn cn args =>
    let some dt := findType p ns tn | throw s!"missing ADT {tn}"
    let some ct := dt.constructors.find? (·.name == cn) | throw s!"missing constructor {tn}.{cn}"
    let (_, inst) ← (Load.instantiateConstructor dt ct.id.constructorIndex t).mapError reprStr
    unless args.length == inst.payloadTypes.length do throw s!"wrong constructor arity for {tn}.{cn}"
    let mut values := #[]
    for a' in args, t' in inst.payloadTypes do
      values := values.push (← inputValue p ns a' t')
    return .constructed inst values.toList
  throw s!"argument does not have the entry's instantiated type {repr t}"
termination_by sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (by assumption : a' ∈ args); omega)

private def outputValue (p : Program) (ns : Names) : Value → Except String Json
  | .word w => pure (json% {word:$(w)})
  | .integer n => pure (json% {integer:$(n)})
  | .bool b => pure (json% {bool:$(b)})
  | .unit => pure "unit"
  | .string bs => pure (json% {string:$(bs)})
  | .product a b => do return json% {pair:[$(← outputValue p ns a), $(← outputValue p ns b)]}
  | .constructed inst args => do
    let some ct := p.signatures.constructor? inst.constructor | throw "unknown returned constructor"
    let some n := qualified ns inst.constructor.dataType | throw "returned ADT has no qualified identity"
    return json% {type:$(n), ctor:$(ct.name), types:$(inst.parameterSubstitution.map (toJson ·.2)),
      args:$(← args.mapM (outputValue p ns))}
  | .proxy t => pure (json% {proxy:$(toJson t)})
  | _ => throw "no extensional observation for this source value"

def unavailable (status reason : String) := json% {status:$(status), reason:$(reason)}

def execute (p : Program) (ns : Names) (i : Invocation) : Except String Json := do
  let some f := p.signatures.functions.find? (fun f => qualified ns f.id == some i.entry)
    | return unavailable "missingBody" i.entry
  let types ← i.types.mapM (typeOfInput p ns)
  unless types.length == f.scheme.parameters.length do throw "entry type argument count"
  let sub := f.scheme.parameters.zip types
  let inst ← (Load.instantiateFunction f (ParameterSubstitution.apply sub f.scheme.body) (some types)).mapError reprStr
  let evidence ← i.evidence.mapM (inputEvidence p ns)
  unless evidence.map (·.goal) == inst.predicates do throw "entry evidence does not cover its ordered predicates"
  unless i.args.length == f.parameterTypes.length do throw "entry argument count"
  let args ← (i.args.zip f.parameterTypes).mapM fun (a,t) => inputValue p ns a (ParameterSubstitution.apply sub t)
  let some body := Eval.functionInstance? p inst | return unavailable "missingBody" i.entry
  let (s, support) ← i.initial.prepare
  let some (out, heap) := (Eval.invokeBody p body (evidence.map fun e => (e.goal, e)) args).outcome ⟨[],s⟩
    | return unavailable "noOutcome" i.entry
  let outcome ← match out with
    | .ok v => pure (json% {returned:$(← outputValue p ns v)})
    | .error (.refused r) =>
      let refusal := unavailable "evaluatorRefusal" (reprStr r)
      if i.inspectCapturedRead == some true then
        let some value := capturedRead? p body (evidence.map fun e => (e.goal, e)) ⟨[],s⟩
          | throw "could not evaluate the captured read"
        return refusal.setObjVal! "capturedRead" (← outputValue p ns value)
      return refusal
    | .error (.fault r) => do
      if let some bs := revertData? r then pure (json% {revert:$(bs)})
      else match r with
        | .halted (.output bs) => pure (json% {output:$(bs)})
        | .halted .stop => pure (toJson "stop")
        | .halted .invalid => pure (toJson "invalid")
        | .halted (.selfdestruct beneficiary) => pure (json% {selfdestruct:$(beneficiary)})
        | .uninitializedLocation _ => pure (json% {fault:"uninitializedLocation"})
        | .danglingLocation _ => pure (json% {fault:"danglingLocation"})
        | _ => pure (json% {fault:$(toJson r)})
  let t ← match i.control with
    | some c => plant c.field c.key c.value heap.evm
    | none => pure heap.evm
  match observeState s t support with
  | .error why => return json% {status:"uncertifiedState", outcome:$(outcome), reason:$(why)}
  | .ok state => return json% {status:"executed", outcome:$(outcome), state:$(state)}

end Comparison
