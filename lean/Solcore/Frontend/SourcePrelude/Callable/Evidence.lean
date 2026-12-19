import Solcore.Frontend.SourcePrelude.Callable.Shape
import Solcore.Frontend.SourcePrelude.Head

namespace Solcore.Frontend.SourcePrelude.Callable
open SourceInference TypeSystem

abbrev Observations := List (Ty × Shape)

def containsFunction : Ty → Bool
  | .function .. => true
  | .application a b | .product a b | .mapping a b => containsFunction a || containsFunction b
  | .proxy a | .comptime a => containsFunction a
  | _ => false

/-- An observed callable keeps its boundaries also inside an argument's type
application or product. Do not infer boundaries by destructuring the erased domain. -/
def observe (type : Ty) (shape : Shape) : Observations :=
  if shape == .unknown then [] else (type,shape) :: match type, shape with
  | .application f a, .nominal xs =>
    observe f (.nominal xs.dropLast) ++ observe a (xs.getLast?.getD .unknown)
  | .product a b, .fields [x,y] => observe a x ++ observe b y
  | .function a b, .fn ps r => observe a (product ps) ++ observe b r
  | _, _ => []
termination_by structural type

private def uniqueShape (observations : Observations) (t : Ty) : Shape := Id.run do
  let candidates := (observations.filterMap (fun (key, shape) => if key == t then some shape else none)).eraseDups
  if let [s] := candidates then return s
  return .unknown

private def bindings (t : Ty) (s : Shape) : List (TypeParameterId × Shape) :=
  (observe t s).filterMap fun (k, v) => match k with
    | .parameter p => some (p,v)
    | _ => none

private def instantiateShape (bs : List (TypeParameterId × Shape)) : Ty → Shape
  | .parameter p => (bs.lookup p).getD .unknown
  | .product a b => .fields [instantiateShape bs a, instantiateShape bs b]
  | .constructor (.declaration _) => .nominal []
  | .application f a => match instantiateShape bs f with
    | .nominal xs => .nominal (xs ++ [instantiateShape bs a])
    | _ => .unknown
  | _ => .unknown

def selectedDictionary (goal : ProgramPredicate) (trait : Resolved.DeclarationId)
    (n : Nat) : Except Error TypedTraitResolution.Evidence := do
  let id := dictionaryId trait n
  let rule : ProgramImplRule := ⟨.declaration id, head trait id n, [], false⟩
  let some [] := TypedTraitResolution.matchImplHead? rule goal | throw (.noTraitImplementation goal)
  return .byImpl goal rule.id []

private abbrev GoalShapes := Shape × List Shape

private def pick (observed : Observations) (t : Ty) (s : Shape) :=
  if s == .unknown then uniqueShape observed t else s

mutual
/-- Carry an ordinary implementation's head substitution into its premises. Two parameters
with the same erased type can denote callables of different arities in the same tree. -/
def selectTree (context : Context) (state : State) (observed : Observations)
    (shapes : GoalShapes) : TypedTraitResolution.Evidence → Except Error TypedTraitResolution.Evidence
  | .byAssumption goal => return .byAssumption goal
  | .byImpl goal impl premises => do
    let subject := pick observed goal.subject shapes.1
    if let .declaration trait := goal.trait then
      if isBuiltinSumModule trait.moduleId && impl == .declaration (dictionaryId trait 1) then
        if let .fn ps _ := subject then return ← selectedDictionary goal trait ps.length
        -- Without a source shape only the original rule set may discharge the goal.
        match ← Detail.solveNormalizedPredicate context state goal with
        | .assumption p => return .byAssumption p
        | .implementation proof => return proof
    if premises.isEmpty then return .byImpl goal impl []
    let some rule := context.signatures.implRules.find? (·.id == impl) | throw (.noTraitImplementation goal)
    let args := goal.arguments.zipIdx.map fun (t,i) => pick observed t (shapes.2[i]?.getD .unknown)
    let bs := bindings rule.head.subject subject ++ (rule.head.arguments.zip args).flatMap fun (t,s) => bindings t s
    let children := rule.wherePredicates.map fun p =>
      (instantiateShape bs p.subject, p.arguments.map (instantiateShape bs))
    return .byImpl goal impl (← selectList context state observed premises children)
termination_by e => sizeOf e

private def selectList (context : Context) (state : State) (observed : Observations) :
    List TypedTraitResolution.Evidence → List GoalShapes → Except Error (List TypedTraitResolution.Evidence)
  | [], _ => return []
  | e :: rest, ss => do
    let selected ← selectTree context state observed (ss.headD (.unknown, [])) e
    return selected :: (← selectList context state observed rest (ss.drop 1))
termination_by xs _ => sizeOf xs
end

end Solcore.Frontend.SourcePrelude.Callable
