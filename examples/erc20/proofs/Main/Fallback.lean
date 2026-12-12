import Sol.Main
import Solcore.Abi.StaticWord
import Solcore.Prove.Tactic.Sites
import Solcore.Prove.Tactic.Match

namespace MiniERC20
open Solcore Prove SourceSemantics Dynamic Eval
open Sol.Main.main.MiniERC20

theorem original_dispatch :
    contract.runtime = some «$solcore$dispatch$main».id ∧ contract.fallback = none ∧
    contract.methods = [⟨"run", run.id, "0xc0406226", "run()", false⟩] :=
  ⟨rfl, rfl, rfl⟩

-- The loader emits kernel constants without executable code. Read this project's
-- documents through the same reader for the two concrete evaluator runs.
private def readOn (base : Load.Library) (file : System.FilePath) (name : Lean.Name) :
    Lean.Elab.Command.CommandElabM Load.Library := do
  let json ← Lean.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let lib ← Lean.ofExcept ((Load.readLibrary (some base) json).mapError reprStr)
  let some loaded := (Load.libraries.getState (← Lean.getEnv)).find? (·.namespaceName == name)
    | throwError "missing imported library {name}"
  unless lib.hash == loaded.library.hash do
    throwError "{file} differs from the imported {name}"
  return lib

private def ownProgram (lib : Load.Library) : Program :=
  ⟨lib.ownSignatures, lib.definitions.toList.map Prod.snd, lib.methods.toList.map Prod.snd⟩

run_cmd
  let dir := (System.FilePath.mk (← Lean.getFileName)).parent.getD "." / ".." / ".solcore" / "Sol"
  let prelude ← Lean.ofExcept (Load.readPrelude.mapError reprStr)
  -- std's document is in the project's copy of std's proofs, beside its loader `SolStd.Std`.
  let std ← readOn prelude (dir / ".." / "StdProofs" / ".solcore" / "SolStd" / "std.sail.json") `Sol.Std
  let main ← readOn std (dir / "main.sail.json") `Sol.Main
  let program := ((ownProgram prelude).extend (ownProgram std)).extend (ownProgram main)
  let some runtime := main.contracts.findSome? (fun c =>
      if c.name == "main:main.MiniERC20" then c.runtime else none)
    | throwError "missing MiniERC20 runtime entry"
  let some entry := program.signatures.functions.find? (·.id == runtime)
    | throwError "missing signature for the runtime entry"
  -- Withhold only the default fallback body. The same execution must reach its
  -- missing function instance, so matching revert bytes alone cannot pass.
  let some (_, fallback) := std.definitions.find? (·.1 == "std:dispatch.fallback_default_implementation")
    | throwError "missing default fallback"
  let withoutFallback := { program with
    functions := program.functions.filter (·.body.owner != fallback.body.owner) }
  let call := Tactic.instantiate entry []
  let calls : List (String × List Nat) := [("approve(address,uint256)", [7, 23]), ("mint(uint256)", [23])]
  for (signature, args) in calls do
    let selector := Abi.V1.selectorFromSignatureBytes signature.toUTF8
    let calldata := selector.bytes.toList ++ args.flatMap (fun n => Evm.wordBytes (.ofNatModulo n))
    let initial : Evm.State := { call := { calldata, callvalue := Core.Word.zero } }
    let some (.error (.fault (.halted (.revert bytes))), _) :=
        (applyFunction program call [] []).outcome ⟨[], initial⟩
      | throwError "expected the runtime entry to revert for {signature}"
    unless bytes == [0x49, 0x24, 0xae, 0xf0] do
      throwError "unexpected fallback revert data for {signature}: {bytes}"
    let some (.error (.refused (.failed "function instance")), _) :=
        (applyFunction withoutFallback call [] []).outcome ⟨[], initial⟩
      | throwError "{signature} did not reach the default fallback"

end MiniERC20
