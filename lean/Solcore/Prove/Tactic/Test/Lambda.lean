import Solcore.Prove.Tactic.Test.Fixture

/-! Lambdas and closures, on the tactic tests' std.

`fixtures/lambdas/lambda.sol` is the source, module `lambda` of the library `lambdas` (a second
library `main` would not load beside the fixture's). `fixtures/lambdas.sol` imports it so the Rust
compiler writes the library's document. A call of a local closure carries evidence of the Rust
compiler's derived `Closure` impl, whose body the loader leaves out ("evidence of a derived impl").
A closure is therefore applied through a parameter of function type, which calls the prelude's
`invoke` with the closure. The laws below carry a closure's own outcome through `invoke`, `apply1`,
`run0` and `call0`. One `solcore_run` then runs a body that creates and passes a lambda, using its
prepared facts. `addTo`'s closure has a parameter and captures an argument. `storeLater`'s returns
unit, and `copyOnCall` calls one closure twice, each call on its own copy of the captured local.
`around` reads its own local after the closure it was passed returns, so `aroundAdd`'s run opens it
inline: a law of `around` could not know that the closure kept `around`'s cells. To
regenerate, run the Rust compiler in `fixtures/`:
`solcore --std-root base --lib lambdas=lambdas --emit-sail -o OUT lambdas.sol`; copy
`OUT/lambdas.sail.json` to `lambdas.sail.json` and update the hash below. -/

solcore_load_project Sol.TestLambda from "fixtures/lambdas.sail.json"
  hash "70f60bfe2fc0918c01094aecde4dc2280e81206384ad11999c78f4dc3dd9c900"

namespace Solcore.Prove.Tactic.Test.Lambda
open Fixture Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

solcore_prepare Sol.TestLambda.lambda.apply1.definition as Apply1
solcore_prepare Sol.TestLambda.lambda.run0.definition as Run0
solcore_prepare Sol.TestLambda.lambda.call0.definition as Call0
solcore_prepare Sol.TestLambda.lambda.addTo.definition as AddTo
solcore_prepare Sol.TestLambda.lambda.storeLater.definition as StoreLater
solcore_prepare Sol.TestLambda.lambda.copyOnCall.definition as CopyOnCall
solcore_prepare Sol.TestLambda.lambda.around.definition as Around
solcore_prepare Sol.TestLambda.lambda.aroundAdd.definition as AroundAdd
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeUnit in Sol.TestStd.program
  at [.unit]
solcore_prepare Sol.Prelude.invokable0.invoke.definition as InvokeNone in Sol.TestStd.program
  at [.word]

/-- A cell that holds a value. -/
local macro "cell " t:term:max v:term:max : term => `(({ type := $t, value := some $v } : Cell))

/-- `closure_cases o`: after `solcore_run`, the goal is the closure's outcome `o` on both sides,
one of them inside the caller's match on it; each case of `o` closes by `rfl`. -/
local macro "closure_cases " o:term : tactic =>
  `(tactic| (generalize $o = o; rcases o with _ | ⟨_ | _, _⟩ <;> rfl))

variable {p : Program} (ext : Sol.TestLambda.program.Extends p)
include ext

/-! ## A closure's outcome through `invoke` and the functions that call their parameter -/

theorem invokeWord_closure (fn : Closure) (x : Word) (h : Heap) :
    (invokeBody p (InvokeWord.body p) [] [.closure fn, .word x]).outcome h =
      (closureStep evalFunctionStatements p fn [.word x]).outcome
        ⟨h.cells ++ [cell (.function .word .word) (.closure fn), cell .word (.word x)], h.evm⟩ := by
  solcore_run InvokeWord
  closure_cases (closureStep evalFunctionStatements p fn [.word x]).outcome _

theorem invokeUnit_closure (fn : Closure) (h : Heap) :
    (invokeBody p (InvokeUnit.body p) [] [.closure fn, .unit]).outcome h =
      (closureStep evalFunctionStatements p fn []).outcome
        ⟨h.cells ++ [cell (.function .unit .unit) (.closure fn), cell .unit .unit], h.evm⟩ := by
  solcore_run InvokeUnit
  closure_cases (closureStep evalFunctionStatements p fn []).outcome _

theorem invokeNone_closure (fn : Closure) (h : Heap) :
    (invokeBody p (InvokeNone.body p) [] [.closure fn, .unit]).outcome h =
      (closureStep evalFunctionStatements p fn []).outcome
        ⟨h.cells ++ [cell (.function .unit .word) (.closure fn), cell .unit .unit], h.evm⟩ := by
  solcore_run InvokeNone
  closure_cases (closureStep evalFunctionStatements p fn []).outcome _

theorem apply1_closure (fn : Closure) (x : Word) (h : Heap) :
    (applyFunction p Apply1.instantiation [] [.closure fn, .word x]).outcome h =
      (closureStep evalFunctionStatements p fn [.word x]).outcome
        ⟨h.cells ++ [cell (.function .word .word) (.closure fn), cell .word (.word x),
          cell (.function .word .word) (.closure fn), cell .word (.word x)], h.evm⟩ := by
  have invoked := invokeWord_closure ext
  solcore_run Apply1
  closure_cases (closureStep evalFunctionStatements p fn [.word x]).outcome _

/-- `run0` falls through, so it returns unit whatever unit value the closure returns. -/
theorem run0_closure (fn : Closure) (h : Heap) :
    (applyFunction p Run0.instantiation [] [.closure fn]).outcome h =
      match (motive := _ → Option (Except Stop Value × Heap))
          (closureStep evalFunctionStatements p fn []).outcome
          ⟨h.cells ++ [cell (.function .unit .unit) (.closure fn),
            cell (.function .unit .unit) (.closure fn), cell .unit .unit], h.evm⟩ with
      | some (.ok _, k) => some (.ok .unit, k)
      | other => other := by
  have invoked := invokeUnit_closure ext
  solcore_run Run0
  closure_cases (closureStep evalFunctionStatements p fn []).outcome _

theorem call0_closure (fn : Closure) (h : Heap) :
    (applyFunction p Call0.instantiation [] [.closure fn]).outcome h =
      (closureStep evalFunctionStatements p fn []).outcome
        ⟨h.cells ++ [cell (.function .unit .word) (.closure fn),
          cell (.function .unit .word) (.closure fn), cell .unit .unit], h.evm⟩ := by
  have invoked := invokeNone_closure ext
  solcore_run Call0
  closure_cases (closureStep evalFunctionStatements p fn []).outcome _

/-! ## Bodies that make a lambda, each by one `solcore_run` -/

/-- A closure with a parameter, which captures the argument `x`. -/
theorem addTo_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p AddTo.instantiation [] [.word x]) h
      (.ok (.word (x.add (Word.ofNatModulo 1)))) h.evm := by
  have applied := apply1_closure ext
  solcore_run AddTo

/-- A closure that returns unit: its body falls through. -/
theorem storeLater_law (k v : Word) (h : Heap) :
    CallOutcome (applyFunction p StoreLater.instantiation [] [.word k, .word v]) h
      (.ok (.word v)) (Evm.sstore k v h.evm) := by
  have applied := run0_closure ext
  solcore_run StoreLater
  exact Evm.sload_sstore_same k v h.evm

/-- A closure copies the captured local when it is made and again at each call, so both calls
see `x` and the caller's local stays `x`. -/
theorem copyOnCall_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p CopyOnCall.instantiation [] [.word x]) h
      (.ok (.word (((x.add (Word.ofNatModulo 1)).add (x.add (Word.ofNatModulo 1))).add x)))
      h.evm := by
  have applied := call0_closure ext
  solcore_run CopyOnCall

/-- `around` runs inline: it reads `y` after the closure returns, and the closure reads its copy of
`x`. -/
theorem aroundAdd_law (x : Word) (h : Heap) :
    CallOutcome (applyFunction p AroundAdd.instantiation [] [.word x]) h
      (.ok (.word (((x.add (Word.ofNatModulo 1)).add x).add (x.add (Word.ofNatModulo 1))))) h.evm := by
  have invoked := invokeWord_closure ext
  solcore_run AroundAdd [Around]

#solcore_check_axioms invokeWord_closure invokeUnit_closure invokeNone_closure apply1_closure
  run0_closure call0_closure addTo_law storeLater_law copyOnCall_law aroundAdd_law

end Solcore.Prove.Tactic.Test.Lambda
