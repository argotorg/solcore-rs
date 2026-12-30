import Solcore.Prove.Load.Method
import Solcore.Prove.Eval.Primitive

/-!
# Meta helpers shared by the tactics

The tactics read a loaded body (`solcore_prepare`, `solcore_loop`, `solcore_trace`) through the
functions here:

* `loadedTerm` puts loader data in constructor form, stopping at the loader's named identities
  (`loaderIdentities`), so facts stay small and a kernel check can still unfold an identity;
* `Helpers.loadedElements` and `Helpers.listLiteral` read a list, `Helpers.spine` reads only its
  spine;
* `Helpers.valueOfSome` and `Helpers.someLoaded?` read an `Option` a static check returns, and
  `Helpers.integerLiteralValue` an integer literal's value, from its decoded spelling;
* `Helpers.field`, `Helpers.occurrenceIndex`, `Helpers.binderIndex` and `Helpers.numbered` read
  a record's field, an id's index and name a body's generated constants;
* `Helpers.applyProgram` applies a generated constant to the program when it varies with it.
-/

namespace Solcore.Prove.Tactic
open Lean Meta
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval

/-- The last components of the loader's named entries (`X.id`, `X.signature`, `X.definition`,
the library's `program` and `module`): `loadedTerm` keeps a constant so named instead of
unfolding it, as the loader emits these as the identities other data refers to. -/
def loaderIdentities : List String := ["id", "signature", "definition", "program", "module"]

/-- A constant `loadedTerm` keeps: a loader identity or the empty span. -/
def keepsIdentity (e : Expr) : Bool :=
  match e with
  | .const (.str _ last) _ => e.isConstOf ``Load.emptySpan || loaderIdentities.contains last
  | _ => false

namespace Helpers

/-- `ctor (Core.Word.ofNatModulo n)` for a value `ctor w` whose word reduces to the numeral `n`:
literals keyed by the decoded number, whatever digit operations spelled them. -/
def wordLiteral? (ctor : Name) (v : Expr) : MetaM (Option Expr) := do
  unless v.isAppOf ctor do return none
  let magnitude ← whnf (← mkAppM ``Fin.val #[v.appArg!])
  let some n ← getNatValue? magnitude | return none
  return some (mkApp (mkConst ctor) (mkApp (mkConst ``Core.Word.ofNatModulo) (mkNatLit n)))

/-- A byte written as a numeral, `(n : UInt8)`. -/
def isByteNumeral (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``UInt8 && (e.getArg! 1).isRawNatLit

/-- One step of `loadedTerm`: an expression it keeps, or its head in constructor form. A byte
numeral is kept: its constructor form carries a proof of the bound, and a run's `simp` folds
that form to a numeral of a numeral, which prints as `OfNat.ofNat 122`. -/
def loadedStep (e : Expr) : MetaM TransformStep := do
  if e.isLit || e.isFVar || keepsIdentity e || isByteNumeral e || (← isType e) || (← isProof e) then
    return .done e
  let v ← whnfHeadPred e (fun x => return !keepsIdentity x)
  if v.isLit || v.isFVar || keepsIdentity v then return .done v
  -- Assembly literals at the public word type, whatever the loader's `Fin` modulus spelling.
  if let some w ← wordLiteral? ``Evm.Yul.Literal.word v then return .done w
  -- A literal's constant word likewise: a run's `simp` would fold `Fin.mk n _` to a `Fin`
  -- numeral, which no fact about a `Word` matches.
  if let some w ← wordLiteral? ``ConstantValue.word v then return .done w
  if v.isAppOf ``Nat.succ then
    if let some n ← getNatValue? v then return .done (mkNatLit n)
  return .continue (some v)

end Helpers

namespace Helpers

/-- The word and integer leaves of a literal's constant, in order: `Core.Word` or `Int` each. -/
def constantLeafTypes : Expr → Array Expr
  | .app function argument =>
      if function.isConstOf ``ConstantValue.word then #[mkConst ``Core.Word]
      else if function.isConstOf ``ConstantValue.integer then #[mkConst ``Int]
      else match function with
        | .app head left =>
            if head.isConstOf ``ConstantValue.product || head.isConstOf ``ConstantValues.cons then
              constantLeafTypes left ++ constantLeafTypes argument
            else if head.isConstOf ``ConstantValue.constructed then constantLeafTypes argument
            else #[]
        | _ => #[]
  | _ => #[]

/-- `constant` with its word and integer leaves replaced, in order, by `leaves`. -/
def replaceConstantLeaves : Expr → StateM (List Expr) Expr
  | .app (.app head left) argument => do
      if head.isConstOf ``ConstantValue.product || head.isConstOf ``ConstantValues.cons then
        return mkApp2 head (← replaceConstantLeaves left) (← replaceConstantLeaves argument)
      else if head.isConstOf ``ConstantValue.constructed then
        return mkApp2 head left (← replaceConstantLeaves argument)
      else return mkApp2 head left argument
  | .app function argument => do
      if function.isConstOf ``ConstantValue.word || function.isConstOf ``ConstantValue.integer then
        match ← get with
        | leaf :: rest => set rest; return mkApp function leaf
        | [] => return mkApp function argument
      else return mkApp function argument
  | constant => return constant

/-- `k vars c'` for `c'` the constant with a fresh variable at each word and integer leaf. A run
spells those leaves as its simplification left them (`7`, not `Nat.succ 6`), so a fact about a
literal's constant is stated for every leaf; at a `word` or `integer` payload its check does not
read the leaf. -/
def withConstantLeaves {α} [Inhabited α] (constant : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let types := constantLeafTypes constant
  withLocalDeclsDND (types.mapIdx fun i type => (Name.mkSimple s!"leaf{i}", type)) fun vars =>
    k vars ((replaceConstantLeaves constant).run' vars.toList)

end Helpers

/-- Constructor form of closed loader data, retaining the loader's named identities. Kernel
reduction of a discriminant can still inspect an identity to choose a branch. -/
def loadedTerm (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := Helpers.loadedStep) (skipConstInApp := true)

namespace Helpers

/-- An integer literal's value `v`, a word keyed by its decoded numeral (`wordLiteral?`): the
spelling can contain several digit operations, which are definitionally equal but have different
simp discrimination keys. -/
def literalValue (v : Expr) : MetaM Expr := do
  let v ← whnf v
  if let some w ← wordLiteral? ``Value.word v then return w
  loadedTerm v

/-- A numeric literal's sign and magnitude, decoded from its spelling by `numericLiteralValue?`
and `negativeLiteralMagnitude?` run here, not by reduction: reduced, the spelling's digits are a
term that grows much faster than their count. `none` when the spelling is no string literal. -/
def literalMagnitude? (literal : Expr) : MetaM (Option (Option (Bool × Nat))) := do
  let spelling (s : Expr) : MetaM (Option String) := do
    let .lit (.strVal s) ← whnf s | return none
    return some s
  let source? : Option Syntax.CoreLiteralValue ← match_expr ← whnf literal with
    | Syntax.CoreLiteralValue.decimal s => pure ((← spelling s).map .decimal)
    | Syntax.CoreLiteralValue.hexadecimal s => pure ((← spelling s).map .hexadecimal)
    | Syntax.CoreLiteralValue.string _ => return some none
    | _ => return none
  let some source := source? | return none
  match numericLiteralValue? source with
  | some n => return some (some (false, n))
  | none => return some ((negativeLiteralMagnitude? source).map ((true, ·)))

/-- `integerLiteralValue? literal res` as `literalValue` gives a `some`'s value: `none` when it is
`none`. The value is built from the decoded magnitude (`literalMagnitude?`), a numeral, so a
literal of any length has a numeral in its fact; the fact's `rfl` is the kernel's to check.
A spelling that is not a string literal reduces as it is. -/
def integerLiteralValue (literal res : Expr) : MetaM (Option Expr) := do
  let reduced : MetaM (Option Expr) := do
    let v ← whnf (mkApp2 (mkConst ``integerLiteralValue?) literal res)
    if v.isAppOf ``Option.some then return some (← literalValue v.appArg!)
    return none
  let some decoded ← literalMagnitude? literal | reduced
  let some (negative, magnitude) := decoded | return none
  let some raw ← getNatValue? (← whnf (mkApp (mkConst ``IntegerLiteralResolution.rawValue) res))
    | reduced
  unless magnitude == raw do return none
  let v ← whnf (mkApp3 (mkConst ``integerLiteralValueAt?) (toExpr negative) (mkNatLit raw)
    (mkApp (mkConst ``IntegerLiteralResolution.targetType) res))
  if v.isAppOf ``Option.some then return some (← literalValue v.appArg!)
  return none

/-- The elements of a list, each as `loadedTerm` gives it, with one cache for all of them. The
spine is walked in a loop: `loadedTerm` of the whole list nests one level per element, and a
body's nodes and sites grow with the body. -/
def loadedElements (e : Expr) : MetaM (Array Expr) := do
  let mut cache := {}
  let mut xs := #[]
  let mut e := e
  repeat
    let v ← whnfHeadPred e (fun x => return !keepsIdentity x)
    match_expr v with
    | List.cons _ x rest =>
      let (x, next) ← Meta.transformWithCache x cache (pre := loadedStep) (skipConstInApp := true)
      xs := xs.push x
      cache := next
      e := rest
    | List.nil _ => return xs
    | _ => throwError "expected a list of loaded data, got {v}"
  return xs

/-- The elements of a list literal, as they are. -/
def listLiteral (e : Expr) : MetaM (Array Expr) := do
  let some xs ← getListLit? e | throwError "expected a list of loaded data, got {e}"
  return xs

/-- The elements of a list term, reduced only at its spine. -/
def spine (e : Expr) : MetaM (Array Expr) := do
  let mut xs := #[]
  let mut e := e
  repeat
    match_expr ← whnf e with
    | List.cons _ x rest =>
      xs := xs.push x
      e := rest
    | List.nil _ => return xs
    | _ => throwError "expected a list, got {e}"
  return xs

/-- The value inside the `some` that `operation` reduces to, as it is. -/
def valueOfSome (operation : Expr) : MetaM Expr := do
  let result ← whnf operation
  unless result.isAppOf ``Option.some do throwError "static check returned none:{indentExpr operation}"
  return result.appArg!

/-- The value inside the `some` that `operation` reduces to, as `loadedTerm` gives it; `none` when
it does not reduce to a `some`. -/
def someLoaded? (operation : Expr) : MetaM (Option Expr) := do
  let v ← whnf operation
  if v.isAppOf ``Option.some then return some (← loadedTerm v.appArg!)
  return none

/-- `some value = some value`, by `rfl`. -/
def reflSome (value : Expr) : MetaM Expr := do
  mkEqRefl (← mkSome (← inferType value) value)

/-- The field projection `n` of `x`, unreduced. -/
def field (n : Name) (x : Expr) : Expr := mkApp (mkConst n) x

/-- `parent.str (label ++ toString i)`: how `solcore_prepare` names a body's `i`-th fact or
context of a kind (`lookup3`, `context0`, …). -/
def numbered (parent : Name) (label : String) (i : Nat) : Name :=
  parent.str (label ++ toString i)

/-- The index of an occurrence id (`StatementId` or `ExpressionId`): its `occurrence.index`. -/
def occurrenceIndex (id : Expr) : MetaM Nat := do
  let index := id.appArg!.appArg!
  let some i ← getNatValue? index | throwError "invalid occurrence index {index}"
  return i

/-- The index of a binder's local id. -/
def binderIndex (binder : Expr) : MetaM Nat := do
  let id ← loadedTerm (field ``TypedBinder.id binder)
  let some i ← getNatValue? id.appArg! | throwError "invalid binder {binder}"
  return i

/-- A generated constant, applied to the program `p` when it takes one. -/
def applyProgram (n : Name) (p : Expr) : MetaM Expr := do
  let c := mkConst n
  if let .forallE _ domain _ _ ← inferType c then
    if domain.isConstOf ``SourceSemantics.Program then return mkApp c p
  return c

end Helpers
end Solcore.Prove.Tactic
