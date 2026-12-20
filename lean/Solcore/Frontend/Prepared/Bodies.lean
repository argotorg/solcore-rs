import Solcore.Frontend.Prepared.DerivedAbi

/-! The body obligations of a prepared module's declarations: written functions, written and
derived implementations' methods, and the `Generic` methods. -/

set_option autoImplicit false

namespace Solcore.Frontend.Prepared

open Syntax

/-- Body obligations retain the source impl and method index when there is
an enclosing dictionary. Generic bodies already have resolved types. -/
inductive BodyTask where
  | function (signature : FunctionSignature) (body : Body)
  | implMethod (implementation : ImplDecl) (index : Nat) (decl : FunctionDecl)
  | genericMethod (plan : Generic.Plan) (direction : Generic.Direction)
  deriving Repr

def Declaration.bodies (d : Declaration) : List BodyTask :=
  match d.head with
  | .function sig body => [.function sig body]
  | .genericMethod plan direction => [.genericMethod plan direction]
  | .source {value := .impl i, ..} => methods i
  | .derivedAbi plan => methods (DerivedAbi.impl plan)
  | _ => []
where
  methods (i : ImplDecl) : List BodyTask :=
    i.value.methods.zipIdx.map fun (method, index) => .implMethod i index method.value.declaration

/-- Each method of a derived ABI implementation is a body obligation. -/
theorem Declaration.bodies_derivedAbi (d : Declaration) (plan : AbiPlan) (h : d.head = .derivedAbi plan) :
    d.bodies.length = (DerivedAbi.impl plan).value.methods.length := by
  simp [Declaration.bodies, Declaration.bodies.methods, h]

/-- Resolve and check in a second pass. Every task sees the complete set of
heads. An error from a written, generated or implementation method body
aborts the traversal. -/
def Module.checkBodies {ε α : Type} (m : Module)
    (check : Module → Declaration → BodyTask → Except ε α) : Except ε (List α) := do
  let mut checked := #[]
  for decl in m.declarations do
    for task in decl.bodies do
      checked := checked.push (← check m decl task)
  return checked.toList

end Solcore.Frontend.Prepared
