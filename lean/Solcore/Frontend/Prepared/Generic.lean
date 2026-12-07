import Solcore.Frontend.ProgramSignatures

/-! Declaration-side Generic plans, after name resolution and alias expansion. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared.Generic

open TypeSystem

/-- The same term describes a constructor pattern and the corresponding
constructor expression. Locals are numbered across arms, in field order. -/
inductive Term where
  | field (ty : Ty) (index : Nat)
  | ctor (ty : Ty) (id : ProgramDataConstructorId) (fields : List Term)
  | unit
  | pair (left right : Term)
  | inl (sum : Ty) (payload : Term)
  | inr (sum : Ty) (payload : Term)
  deriving Repr, Inhabited

def Term.type : Term → Ty
  | .field ty _ | .ctor ty .. | .inl ty _ | .inr ty _ => ty
  | .unit => .unit
  | .pair a b => .product a.type b.type

structure Arm where
  pattern : Term
  result : Term
  deriving Repr

def Arm.inverse (arm : Arm) : Arm := ⟨arm.result, arm.pattern⟩

structure Plan where
  generic : Resolved.DeclarationId
  dataType : ProgramDataSignature
  nominal : Ty
  representation : Ty
  fromArms : List Arm
  deriving Repr

def Plan.toArms (p : Plan) : List Arm := p.fromArms.map Arm.inverse

@[simp] theorem Plan.inverse_toArms (p : Plan) : p.toArms.map Arm.inverse = p.fromArms := by
  simp [toArms, List.map_map, Function.comp_def, Arm.inverse]

inductive Direction where
  | fromAdt | toAdt
  deriving Repr, DecidableEq

def Plan.method (p : Plan) : Direction → Ty × Ty × List Arm
  | .fromAdt => (p.nominal, p.representation, p.fromArms)
  | .toAdt => (p.representation, p.nominal, p.toArms)

/-- An interpreter or an elaborator supplies its own constructors. A field
is a leaf even when its value has constructor structure. -/
inductive Constructor where
  | nominal (id : ProgramDataConstructorId)
  | unit | pair | inl | inr
  deriving Repr, DecidableEq

structure Constructors (α : Type) where
  construct : Constructor → List α → α
  unpack : Constructor → α → Option (List α)

private structure Pattern (α : Type) where
  bindFields : α → Option (List (Nat × α))
  build : List (Nat × α) → Option α

private def Pattern.node {α : Type} (ops : Constructors α) (tag : Constructor)
    (children : List (Pattern α)) : Pattern α where
  bindFields v := do
    let args ← ops.unpack tag v
    guard (args.length == children.length)
    return (← (children.zip args).mapM fun (p, a) => p.bindFields a).flatten
  build fields := do return ops.construct tag (← children.mapM (·.build fields))

private def pattern {α : Type} (ops : Constructors α) : Term → Pattern α
  | .field _ i => ⟨fun x => some [(i, x)], fun fields => fields.lookup i⟩
  | .ctor _ id args => .node ops (.nominal id) (args.map (pattern ops))
  | .unit => .node ops .unit []
  | .pair a b => .node ops .pair [pattern ops a, pattern ops b]
  | .inl _ a => .node ops .inl [pattern ops a]
  | .inr _ a => .node ops .inr [pattern ops a]

/-- Execute either match plan on a constructor view in source arm order. -/
def Plan.apply? {α : Type} (p : Plan) (dir : Direction) (ops : Constructors α)
    (input : α) : Option α :=
  let (_, _, arms) := p.method dir
  arms.findSome? fun arm => do
    let bindings ← (pattern ops arm.pattern).bindFields input
    (pattern ops arm.result).build bindings

/-- Class and manual instance lookup are scoped to the module defining the
ADT. Inputs are checked impl heads, so aliases have already been expanded. -/
structure Scope where
  moduleId : Workspace.ModuleId
  generic : Option Resolved.DeclarationId
  excluded : List String
  manual : List Resolved.DeclarationId
  deriving Repr

private def headAdt? : Ty → Option Resolved.DeclarationId
  | .application f _ => headAdt? f
  | .constructor (.declaration id) => some id
  | _ => none

def Scope.ofModule (env : ProgramEnvironment) (module : ProgramModule)
    (impls : List ProgramImplementationSignature) : Except (List ProgramImportError) Scope := do
  let imports ← buildProgramImports env module.id
  let imported := (imports.traitsNamed "Generic").filter fun d => d.name == some "Generic"
  let generic := ((ProgramEnvironment.uniqueDeclaration? imported).orElse fun _ =>
    env.localTrait? module.id "Generic").map (·.id)
  let visible := reachableProgramModules env module.id
  let manual := impls.filterMap fun i => do
    let classId ← generic
    guard (i.head.trait == .declaration classId && visible.contains i.id.moduleId)
    headAdt? i.head.subject
  let excluded := module.source.items.flatMap fun i => match i.value with
    | .pragmaDecl p =>
      if p.value.name.value == "no-generic-instance-for" then p.value.items.map (·.value) else []
    | _ => []
  return ⟨module.id, generic, excluded, manual⟩

private def product : List Term → Term
  | [] => .unit
  | [field] => field
  | first :: second :: rest => .pair first (product (second :: rest))

private def tagArms (sum : Ty → Ty → Ty) : List Arm → Option (Ty × List Arm)
  | [] => none
  | [arm] => some (arm.result.type, [arm])
  | arm :: next :: rest => do
    let (tail, arms) ← tagArms sum (next :: rest)
    let ty := sum arm.result.type tail
    return (ty, {arm with result := .inl ty arm.result} ::
      arms.map fun a => { a with result := .inr ty a.result })

inductive Error where
  | manualConflict (adt : Resolved.DeclarationId)
  deriving Repr, DecidableEq

/-- Check visibility and the declaration-side opt-out before asking for a
resolved signature. An enclosing contract binder cannot be recovered from
the nominal instance head. A manual impl needs the pragma even for an
otherwise ineligible ADT, as in the compiler's coherence diagnostic. -/
def Scope.classFor (scope : Scope) (id : Resolved.DeclarationId) (name : String)
    (empty : Bool) (enclosingBinders : Nat) : Except Error (Option Resolved.DeclarationId) := do
  let some generic := scope.generic | return none
  if id.moduleId != scope.moduleId || scope.excluded.contains name then return none
  if scope.manual.contains id then throw (.manualConflict id)
  if empty || enclosingBinders != 0 then return none
  return some generic

/-- Construct the two directions for an eligible ADT, using the sum identity
of the prelude selected by the workspace. -/
def plan (generic sumId : Resolved.DeclarationId) (adt : ProgramDataSignature) : Option Plan := do
  let ty := Ty.nominal adt.id (adt.parameters.map Ty.parameter)
  let mut next := 0
  let mut arms := #[]
  for c in adt.constructors do
    let fields := c.payloadTypes.zipIdx.map fun (t, i) => Term.field t (next + i)
    next := next + fields.length
    arms := arms.push ⟨.ctor ty c.id fields, product fields⟩
  let (rep, tagged) ← tagArms (fun a b => Ty.nominal sumId [a, b]) arms.toList
  return ⟨generic, adt, ty, rep, tagged⟩

end Solcore.Frontend.Prepared.Generic
