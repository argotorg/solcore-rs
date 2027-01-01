import StdProofs.Entry.Spine
import StdProofs.Entry.Calls

/-! The certification behind `solcore_prepare_entry C as L` (`Entry/Codec` declares the command):
`prepareEntry` prepares the runtime of the loaded contract `C` and `RunContract.exec`, walks the
dispatch rows (`Entry/Spine`), prepares the fallback (`fallback`), and states `L.certificate :
Certificate`. Each row `m` gets `L.Methods.m.selected`, the runtime's outcome when the header selects
it; a contract without a fallback also gets the default fallback's reverts, `L.default_zero` and
`L.default_value`. `L.CallLeaves`, `L.OneCall` and `L.Calls` specialize the relations of `Entry/Calls`
to this runtime. `codecGaps` records why a row has no generated codec. -/

namespace Solcore.Prove.StdLaws.Entry
open Lean Meta Elab Command
open Project.Entry (field data selected directCall direct prepare rootArgument payload loadContract Selected)
open Frontend SourceInference SourceSemantics Dynamic Eval
open Core (Word)

private def fallback (label base : Ident) (desc : Expr) (call : Selected) (payable : Bool) : CommandElabM Unit := do
  unless call.owner == `Sol.Std.dispatch.«impl#ExecMethod<Fallback($0,(),(),$1)>».exec do
    throwError "expected the loaded fallback ExecMethod"
  let #[_, _, _, v] ← liftTermElabM (payload desc ``Sol.Std.dispatch.Fallback.id)
    | throwError "expected four fields in the fallback descriptor"
  let_expr Value.global fn := v | throwError "expected a global fallback function"
  let fb := field label `Fallback
  prepare fb base call
  let global := field fb `callback
  let descriptor := field fb `descriptor
  data global fn
  data descriptor desc
  let check ← selected fb "checkCallvalue"
  let expected := if payable then `Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<Payable>».checkCallvalue
    else `Sol.Std.dispatch.«impl#MethodLevelCallvalueCheck<NonPayable>».checkCallvalue
  unless check.owner == expected do
    throwError "fallback payable={payable} requires {expected}, but the runtime selected {check.owner}"
  let valuePremise ← if payable then pure #[] else
    pure #[← `(bracketedBinder| (value : Evm.callvalue s = Word.zero))]
  let fbArm := field fb `arm
  elabCommand (← `(solcore_data $fbArm : FallbackArm := ⟨$global, $descriptor, $(field fb `body),
    $(field fb `evidence), ⟨_, _, _, _, rfl, rfl⟩⟩))
  let action := field fb `call
  elabCommand (← `(solcore_data $action : Program → EvalM Value := fun p =>
    invokeBody p ($(field fb `body) p) $(field fb `evidence) [$descriptor]))
  elabCommand (← `(theorem $(field fb `returns_stop) {p : Program} (ext : Program.Extends $base p)
      (s t : Evm.State) $valuePremise:bracketedBinder* (returns : Runs (applyFunction p ($global).instantiation
        ($global).evidence []) s (.ok .unit) t) : Halts ($action p) s (.halted .stop) t := by
    have called := fallback_callback_returns (p := p) (by solcore_extension) $global s t returns
    dsimp only [$global:term] at called
    intro cells
    change CallOutcome (invokeBody p ($(field fb `body) p) $(field fb `evidence) [$descriptor]) _ _ _
    solcore_run $fb:ident [$descriptor:term]))
  elabCommand (← `(theorem $(field fb `halts) {p : Program} (ext : Program.Extends $base p)
      (s t : Evm.State) $valuePremise:bracketedBinder* (why : SemanticFault)
      (exits : Halts (applyFunction p ($global).instantiation ($global).evidence []) s why t) :
      Halts ($action p) s why t := by
    have called := fallback_callback_halts (p := p) (by solcore_extension) $global s t why exits
    dsimp only [$global:term] at called
    intro cells
    change CallOutcome (invokeBody p ($(field fb `body) p) $(field fb `evidence) [$descriptor]) _ _ _
    solcore_run $fb:ident [$descriptor:term]))
  if !payable then
    elabCommand (← `(theorem $(field fb `rejects_value) {p : Program} (ext : Program.Extends $base p)
        (s : Evm.State) (value : Evm.callvalue s ≠ Word.zero) :
        Halts ($action p) s (.halted (.revert nonpayableBytes)) (selectorState nonpayableSelector s) := by
      intro cells
      change CallOutcome (invokeBody p ($(field fb `body) p) $(field fb `evidence) [$descriptor]) _ _ _
      solcore_run $fb:ident [$descriptor:term, value, selectorFault, nonpayableSelector_bytes]))

/-- Why `solcore_prepare_entry` built no codec for a row, by the row's name (`L.Methods.m`). -/
initialize codecGaps : SimpleScopedEnvExtension (Name × String) (NameMap String) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun m (row, why) => m.insert row why }

/-- Prepare and certify the selector chain of the runtime named by a loaded contract. Gives the
rows' labels `L.Methods.m`. -/
def prepareEntry (contract label : Ident) : CommandElabM (Array Ident) := do
  let (_, info, lib) ← loadContract contract
  let some id := info.runtime | throwErrorAt contract "contract has no runtime entry"
  let some (_, key) := lib.ids.find? (·.1 == Load.idPlaceholder id) | throwErrorAt contract "missing runtime identity"
  let runtime := key.getPrefix
  let base := mkCIdent lib.program
  let root := field label `Runtime
  let rootBody := field root `body
  elabCommand (← `(solcore_prepare $(mkCIdent (runtime ++ `definition)) as $root in $base))
  elabCommand (← `(theorem $(field label `runtime_eq) : ($contract).runtime =
    some ($(field root `instantiation)).declaration := rfl))
  elabCommand (← `(/-- The storage a call to this contract can leave from a given entry state. -/
    abbrev $(field label `CallLeaves) :=
      $(mkCIdent ``Solcore.Prove.StdLaws.Entry.CallLeaves) $base ($rootBody $base)))
  elabCommand (← `(/-- The contract's storage before and after one call. -/
    abbrev $(field label `OneCall) :=
      $(mkCIdent ``Solcore.Prove.StdLaws.Entry.OneCall) $base ($rootBody $base)))
  elabCommand (← `(/-- The contract's storage before and after any number of calls. -/
    abbrev $(field label `Calls) :=
      $(mkCIdent ``Solcore.Prove.StdLaws.Entry.Calls) $base ($rootBody $base)))
  let descriptor := field label `descriptor
  let v ← rootArgument ``Sol.Std.dispatch.RunContract.id runtime root
  let #[ms, fb] ← liftTermElabM (payload v ``Sol.Std.dispatch.Contract.id) | throwError "expected Contract(methods, fallback)"
  data descriptor v
  let exec := field label `RunContract
  let execSpec ← selected root "exec"
  unless execSpec.owner == `Sol.Std.dispatch.«impl#RunContract<Contract($0,$1)>».exec do
    throwErrorAt contract "runtime does not delegate to RunContract.exec"
  prepare exec base execSpec
  let go := field label `RunDispatch
  let (rowNames, walk) ← spine lib base (field label `Methods) go (← selected exec "go") ms info.methods
  let members := rowNames.toArray
  let rows := field label `rows
  elabCommand (← `(solcore_data $rows : List Arm := [$members:ident,*]))
  elabCommand (← `(theorem $(field label `methods_eq) : ($rows).map Arm.method = ($contract).methods := rfl))
  elabCommand (← `(theorem $(field label `distinct) : (($rows).map Arm.selector).Nodup := by decide +kernel))
  let payable := info.fallback.any (·.payable)
  fallback label base fb (← selected exec "exec") payable
  let fallbackPkg := field label `Fallback
  let callback := field fallbackPkg `callback
  let body := field exec `body
  let ev := field exec `evidence
  let fbCall := field fallbackPkg `call
  let fbDescriptor := field fallbackPkg `descriptor
  let goDescriptor := field go `descriptor
  let forwarding := field label `forward
  let routed := field label `routed
  elabCommand (← `(theorem $(field label `fallback_eq) :
    (($contract).fallback.map (·.function)).getD Sol.Std.dispatch.fallback_default_implementation.id =
      ($callback).instantiation.declaration := rfl))
  elabCommand (← `(theorem $forwarding {p : Program} (ext : Program.Extends $base p) (s : Evm.State) :
      Forwards (invokeBody p ($body p) $ev [$descriptor]) (invokeBody p ($rootBody p) [] []) s := by
    intro why t k cells
    have step := k cells
    dsimp only [$descriptor:term] at step
    solcore_run $root:ident))
  elabCommand (← `(theorem $routed {p : Program} (ext : Program.Extends $base p) :
      Routed p (invokeBody p ($rootBody p) [] []) ($fbCall p) $rows := by
    apply routed_of_walk ($walk ext)
    · intro s short why t k
      apply $forwarding ext s why t
      intro cells
      dsimp only [$fbCall:term, $fbDescriptor:term] at k
      solcore_run $exec:ident [$descriptor:term, short]
    · intro s full why t k
      apply $forwarding ext s why t
      intro cells
      dsimp only [$goDescriptor:term] at k
      solcore_run $exec:ident [$descriptor:term, full]
    · intro s full miss why t k
      apply $forwarding ext s why t
      intro cells
      dsimp only [$fbCall:term, $fbDescriptor:term] at k
      dsimp only [$goDescriptor:term] at miss
      solcore_run $exec:ident [$descriptor:term, full]))
  let valid ← members.mapM fun r => do
    let fact := mkIdent (r.getId.getPrefix ++ `valid)
    `(Parser.Tactic.simpLemma| $fact:term)
  let returnsStop := field fallbackPkg `returns_stop
  let guardProof ← if payable then `(by
      intro p ext s
      have declared : ($contract).fallback.any (·.payable) = true := rfl
      rw [ite_eq_left (Or.inl declared)]
      exact $returnsStop ext s)
    else `(by
      intro p ext s
      split
      next allowed => exact fun t => $returnsStop ext s t (allowed.resolve_left (by decide))
      next denied => exact $(field fallbackPkg `rejects_value) ext s (fun zero => denied (Or.inr zero)))
  elabCommand (← `(solcore_data $(field label `certificate) : Certificate $base $contract := {
    runtime := $(field root `instantiation)
    body := $rootBody
    rows := $rows
    fallback := $(field fallbackPkg `arm)
    runtime_eq := $(field label `runtime_eq)
    instance_eq := $(field root `instance_eq)
    methods_eq := $(field label `methods_eq)
    valid := by simp [$rows:term, $valid,*]
    distinct := $(field label `distinct)
    fallback_eq := $(field label `fallback_eq)
    fallback_guard := $guardProof
    routed := $routed }))
  let cert := field label `certificate
  for i in [:members.size] do
    let row := members[i]!
    let method := mkIdent row.getId.getPrefix
    let early := members.extract 0 i
    let late := members.extract (i + 1) members.size
    elabCommand (← `(theorem $(field method `selected) {p : Program} (ext : Program.Extends $base p)
        (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
        (header : s.call.calldata.take 4 = $(field method `wire)) :
        (∀ r ∈ ([$early:ident,*] : List Arm), s.call.calldata.take 4 ≠ r.wire) ∧
        (∀ why t, Halts (Arm.call $row p) (enter s) why t → Halts (invokeBody p ($rootBody p) [] []) s why t) :=
      Certificate.hit $cert ext (early := [$early:ident,*]) (row := $row) (late := [$late:ident,*]) rfl fits header))
  if info.fallback.isNone then
    elabCommand (← `(theorem $(field label `default_zero) {p : Program} (ext : Program.Extends $base p)
        (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
        (miss : Misses $rows s) (zero : Evm.callvalue s = Word.zero) :
        Halts (invokeBody p ($rootBody p) [] []) s (.halted (.revert defaultFallbackBytes))
          (selectorState defaultFallbackSelector (enter s)) := by
      apply Certificate.miss $cert ext fits miss
      apply $(field fallbackPkg `halts) ext (enter s) _ zero
      intro cells
      exact default_fallback (by solcore_extension) _))
    elabCommand (← `(theorem $(field label `default_value) {p : Program} (ext : Program.Extends $base p)
        (s : Evm.State) (fits : s.call.calldata.length < Core.wordModulus)
        (miss : Misses $rows s) (value : Evm.callvalue s ≠ Word.zero) :
        Halts (invokeBody p ($rootBody p) [] []) s (.halted (.revert nonpayableBytes))
          (selectorState nonpayableSelector (enter s)) := by
      apply Certificate.miss $cert ext fits miss
      exact $(field fallbackPkg `rejects_value) ext (enter s) value))
  return members.map fun r => mkIdent r.getId.getPrefix

end Solcore.Prove.StdLaws.Entry

