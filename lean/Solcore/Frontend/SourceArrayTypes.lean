import Solcore.Frontend.SourceTypeIdentity
import Solcore.TypeSystem.Type

set_option autoImplicit false

namespace Solcore.Frontend.SourceArrayTypes

open TypeSystem

/-- The three interpretations of bracket syntax in a source type. -/
inductive Location where
  | value | storageTag | memoryTag
  deriving DecidableEq

private def head? : Ty → Option Resolved.DeclarationId
  | .constructor (.declaration id) => some id
  | .application f _ => head? f
  | _ => none

private def argumentLocation (env : ProgramEnvironment) (f : Ty) : Location := Id.run do
  let some id := head? f | return .value
  let some d := env.declarations.find? (·.id == id) | return .value
  if SourceTypeItem.memory.isDeclaration d then return .memoryTag
  if [SourceTypeItem.storage, .mapping, .calldata].any (·.isDeclaration d) then return .storageTag
  return .value

/-- Whether std's root module is loaded. The Rust compiler looks only there for `memory`, `DynArray`
and `array` in bracket syntax (`canonical_std_module_ids`). It loads the modules the entry reaches
through imports and re-exports, regardless of which std modules the environment holds. Without an
entry every module is taken as loaded. -/
def standardLoaded (env : ProgramEnvironment) : Bool :=
  match env.sourceEntry?, standardModuleId? ["std"] with
  | some entry, some root => decide (entry = root) || (reachableProgramModules env entry).contains root
  | _, _ => true

private def arrayHead (env : ProgramEnvironment) (item : SourceTypeItem) : Except String Resolved.DeclarationId := do
  unless standardLoaded env do throw item.name
  let some d := item.declaration? env | throw item.name
  return d.id

private abbrev Result (input : Ty) := {output : Ty // ∀ n, input.VariablesBelow n → output.VariablesBelow n}

private def hasArray : Ty → Bool
  | .application (.constructor (.builtin .memoryArray)) _ => true
  | .application f a | .function f a | .product f a | .mapping f a => hasArray f || hasArray a
  | .comptime a | .proxy a => hasArray a
  | _ => false

/-- Interpret bracket syntax before expanding an alias. This preserves the location
of brackets in the alias's definition and of each argument in its use. -/
def lower (env : ProgramEnvironment) (loc : Location) : (t : Ty) → Except String (Result t)
  | .application f a => do
    if f == .constructor (.builtin .memoryArray) then
      let inn ← lower env (if loc == .storageTag then .storageTag else .value) a
      let tag ← arrayHead env (if loc == .storageTag then .array else .dynArray)
      let elem := Ty.application (.constructor (.declaration tag)) inn.val
      have bounded (n) (ha : a.VariablesBelow n) : elem.VariablesBelow n :=
        (Ty.variablesBelow_application_iff ..).mpr ⟨by simp, inn.property n ha⟩
      if loc == .value then
        let mem ← arrayHead env .memory
        return ⟨.application (.constructor (.declaration mem)) elem, fun n b => (Ty.variablesBelow_application_iff ..).mpr
          ⟨by simp, bounded n ((Ty.variablesBelow_application_iff ..).mp b).2⟩⟩
      return ⟨elem, fun n b => bounded n ((Ty.variablesBelow_application_iff ..).mp b).2⟩
    let fn ← lower env .value f
    let arg ← lower env (if hasArray a then argumentLocation env f else .value) a
    return ⟨.application fn.val arg.val, by intro n; simp; exact fun hf ha => ⟨fn.property n hf, arg.property n ha⟩⟩
  | .product l r => do
    let x ← lower env .value l
    let y ← lower env .value r
    return ⟨.product x.val y.val, by intro n; simp; exact fun a b => ⟨x.property n a, y.property n b⟩⟩
  | .function l r => do
    let x ← lower env .value l
    let y ← lower env .value r
    return ⟨.function x.val y.val, by intro n; simp; exact fun a b => ⟨x.property n a, y.property n b⟩⟩
  | .comptime t => do
    let x ← lower env .value t
    return ⟨.comptime x.val, by simpa using x.property⟩
  | t => pure ⟨t, fun _ h => h⟩

def resolve (env : ProgramEnvironment) (loc : Location) (t : Ty) : Except String (Result t) :=
  if env.profile == .fullSource && hasArray t then lower env loc t else .ok ⟨t, fun _ h => h⟩

end Solcore.Frontend.SourceArrayTypes
