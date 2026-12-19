import Lean.Elab.Command
import Solcore.Prove.Load.Fragment
import Solcore.Prove.Eval.Evaluator

/-! The deployment of `NonPayableCtor`, a contract whose constructor takes no value, run through
the loader and the evaluator to its result. The constructor's start function checks the running
code's length against `datasize`, then copies the runtime section with `dataoffset` and
`datasize` and returns it; at a nonzero value it reverts with the selector `b5988ea3`.

The artifact is given by hand: the closure of the start function in
`fixtures/nonpayablector.sail.json`, as solcore emits it, and the compiled creation section,
which embeds the runtime section at 43. -/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Deployment

open Lean (Json)
open Solcore.Core (Word)
open Solcore.Evm
open Solcore.SourceSemantics.Dynamic (Value)

private def nibble (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def hex : List Char → Bytes
  | a :: b :: rest => UInt8.ofNat (16 * nibble a + nibble b) :: hex rest
  | _ => []

/-- The creation section, 217 bytes. -/
private def creation : Bytes := hex (
  "608060405260d938106026573460195760ae80602b5f395ff35b63b5988ea35f526004601cfd5b5f" ++
  "80fdfe6080604052600e366004116092565b80600114603f575b50601f34156092565b6001146032" ++
  "57634924aef05f526004601cfd5b63b5988ea35f526004601cfd5b63b69ef8a85f3560e01c146001" ++
  "03601657605834156092565b6001146032576065906092565b600114608557476040516020810191" ++
  "825260208152604081016040525190f35b63086385565f526004601cfd5b5f9190801560a7576001" ++
  "1460a257565b5f9150565b506001915056").toList

/-- The runtime section, 174 bytes. -/
private def runtime : Bytes := hex (
  "6080604052600e366004116092565b80600114603f575b50601f34156092565b6001146032576349" ++
  "24aef05f526004601cfd5b63b5988ea35f526004601cfd5b63b69ef8a85f3560e01c146001036016" ++
  "57605834156092565b6001146032576065906092565b600114608557476040516020810191825260" ++
  "208152604081016040525190f35b63086385565f526004601cfd5b5f9190801560a75760011460a2" ++
  "57565b5f9150565b506001915056").toList

private def creationView : ObjectView :=
  { phase := .creation
    image := { path := ["NonPayableCtorDeploy"], bytes := creation,
               embeds := [{ name := "NonPayableCtor", offset := 43, size := 174 }] } }

private def fromReader {α : Type} (x : Load.D α) : Except String α := x.mapError reprStr

/-- The source outcome of the start function from `s`, and the final EVM state. -/
private def deploy (library : Load.Library) (s : State) :
    Except String (Except Stop Value × State) := do
  let signature ← fromReader
    (library.catalog.function "main:main.NonPayableCtor.$solcore$constructor$start")
  let instantiation ← fromReader
    (Load.instantiateFunction signature signature.scheme.body (some []))
  let program := (Load.Fragment.ofLibrary library).program
  let some (out, h) := (applyFunction program instantiation [] []).run.run ⟨[], s⟩
    | throw "the deployment diverged"
  return (out, h.evm)

private def check (library : Load.Library) : Except String Unit := do
  unless library.leftOut.isEmpty && library.definitions.size == 3 do
    throw "incomplete closure"
  let start : State := { call := { code := creation }, objectView? := some creationView }
  let (.error (.fault (.halted (.output bytes))), done) ← deploy library start
    | throw "expected the runtime section"
  unless bytes == runtime && readBytes done.memory 0 174 == runtime && done.memorySize == 192 do
    throw "wrong runtime section or final memory"
  let (.error (.fault (.halted (.revert reason))), failed) ←
      deploy library { start with call.callvalue := Word.ofNatModulo 42 }
    | throw "expected the nonpayable revert"
  unless reason == [0xb5, 0x98, 0x8e, 0xa3] && failed.memorySize == 96 &&
      readWord failed.memory 64 == Word.ofNatModulo 128 do
    throw "wrong revert data or final state"
  let (.error (.refused (.failed why)), _) ← deploy library { start with objectView? := none }
    | throw "a deployment without an object view did not refuse"
  unless why == "Yul: " ++ reprStr (Yul.Reason.opcode .datasize .objectLayoutUnavailable) do
    throw s!"a deployment without an object view refused otherwise: {why}"

run_cmd do
  let directory := (System.FilePath.mk (← Lean.getFileName)).parent.getD "."
  let text ← IO.FS.readFile (directory / "fixtures" / "nonpayablector.sail.json")
  let json ← match Json.parse text with
    | .ok json => pure json
    | .error message => throwError message
  match fromReader (Load.readLibrary none json) >>= check with
  | .ok () => pure ()
  | .error message => throwError message

end Solcore.Prove.Eval.Test.Deployment
