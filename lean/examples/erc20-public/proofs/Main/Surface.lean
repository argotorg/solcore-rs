import Sol.Main
import Solcore.Abi.StaticWord

namespace MiniERC20
open Solcore Sol.Main.main.MiniERC20

theorem public_methods : contract.methods =
    [⟨"mint", mint.id, "0xa0712d68", "mint(uint256)", false⟩,
     ⟨"transferFrom", transferFrom.id, "0x23b872dd", "transferFrom(address,address,uint256)", false⟩,
     ⟨"approve", approve.id, "0x095ea7b3", "approve(address,uint256)", false⟩,
     ⟨"run", run.id, "0xc0406226", "run()", false⟩] := rfl

theorem runtime_entry : contract.runtime = some «$solcore$dispatch$main».id := rfl

theorem dispatch_order :
    («$solcore$dispatch$main».source.nodes.filterMap fun
      | .expression { form := .reference _ (.declaration fn), .. } => some fn.declaration
      | _ => none) = contract.methods.map (·.function) ++ [Sol.Std.dispatch.fallback_default_implementation.id] :=
  rfl

private def selectorHex (signature : String) : String :=
  let bytes := (Abi.V1.selectorFromSignatureBytes signature.toUTF8).bytes.toList
  "0x" ++ String.ofList (bytes.flatMap fun b => [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

-- Use the imported loader rows to run Keccak on each canonical signature.
run_cmd
  let libraries := Prove.Load.libraries.getState (← Lean.getEnv)
  let some main := libraries.find? (·.namespaceName == `Sol.Main)
    | throwError "missing Sol.Main"
  let some token := main.library.contracts.find? (·.name == "main:main.MiniERC20")
    | throwError "missing MiniERC20"
  for row in token.methods do
    let computed := selectorHex row.signature
    unless computed == row.selector do
      throwError "{row.signature} hashes to {computed}, but its loaded selector is {row.selector}"

end MiniERC20
