# Proofs over loaded code

Import `Solcore.Prove.Std.Laws` for the laws of the shipped std and the proof commands.
The root depends on `Sol.Std.program`. A program loaded on std inherits those laws
through its checked chain of prefix extensions. Import `Solcore.Prove.Tactic` for
the evaluator tactics alone.

## A function or method

`solcore_prepare F.definition as A` prepares one loaded body. For a contract method,
use `solcore_prepare C.contract["method"] as A`. A specialization takes `at [types]`
and `with dictionary`. The bridge checks the numbered nodes, binder contexts, direct
calls, method dispatch and match decisions in that body.

Register a `CallOutcome` with `@[solcore_law]`. Use `applyFunction p A.instantiation`
for a function and `invokeBody p (A.body p)` for an impl. `solcore_run A [facts]`
unfolds the body and applies the registered callee laws. Its heap retains the caller's
cells followed by the opaque suffix `freshCells`. `solcore_result A` projects the law to
`Returns` or `Reverts` for every heap with the given EVM state. Direct proofs of these
predicates can also use `solcore_run`. For a loop invariant use `rw [evalLoop_round]`
and `solcore_step A at p [facts]`. For a straight-line Yul block use
`solcore_opcode A at 0 [step]`. A Yul loop can supply its fuel and run.

## Types and field layouts

`solcore_field C.contract["name"] as A, slotName` reads the field's type and accessor,
prepares its prefix size, and proves `A.law` at the computed slot. `A.field` certifies
the table entry. Prefixes reuse already prepared sublayouts. The standard leaves are
unit, word, address and uint256. Use `solcore_size_leaf I : n as S` to register another
leaf. An explicit `using S` on the field selects a previously prepared prefix.

`solcore_size_pair A B as C` and `solcore_size_sum A B as C` compose child layout
packages. `solcore_size_mapping K V as C` instantiates the one-slot theorem.
`mapSize_law`, `identityRep_law` and `storageRep_law` quantify over the admitted input
types. A preparation's `extendsInputs` proves admission. `solcore_storage_rep at T as R`
registers the storage theorem at a type. `solcore_word_rep I as R using encode` prepares
a unary word representation and proves its projection.
`solcore_mapping K V using R.member R.encode as M` proves the lookup and lvalue index
laws using that key dictionary. `solcore_pair_order A B as O` derives lexicographic
comparison from the two components' registered Eq and Ord laws. For nominal types
declared by a user library, add `in Your.program` after the alias. `solcore_derive`
prepares another forwarding function or method and proves the supplied outcome from
its callee laws.

## Strings and dispatch

String values contain bytes. The evaluator tactics append them, take their length,
and reduce Keccak on literal bytes and concrete encoded words. A hash on variable
bytes stays symbolic. `stringAllocation` gives the complete state after allocation.
`stringAllocation_reads` reads back the header, padded payload and next free pointer.
`solcore_run A` uses a local successful allocator step, and `solcore_result A`
uses bounds stated on the initial state.
`revertLit_reverts` takes a proof that the byte length fits in an EVM word.

`solcore_sig_leaf I as A := "name"` proves a loaded signature and its forwarding
function. `solcore_sig_pair A B as AB` joins them with a comma.
`solcore_selector A AB as S at [payability, result, callback]` proves the four-byte
selector. Each command also accepts `in Your.program` after the alias.
`dispatch_return` follows a unit callback through ABI encoding to the frame halt.
`dispatch_unit_output` gives the empty return for a separated, in-range free pointer.

For static calldata, `ArgsUint.wire`, `ArgsAddressUint.wire` and
`ArgsAddressAddressUint.wire` decode `callBytes selector words` after byte four.
`solcore_abi_head_pair` and `solcore_abi_decode_pair` compose a different pair.
The command `solcore_abi_arguments` lifts its decoder to the loaded `abi_decode`.
`wordDispatchEnd` reads back the allocation before RETURN.
`wordDispatchEnd_output` gives its bytes and full state for a separated buffer.

Import `Solcore.Prove.Std.Laws.ABI.Selected` for the global callbacks of arity
zero through three. Apply the codec's `.wire`, then `.outputs` with the method's
`Returns` and a buffer law, or `.reverts` with its `Reverts`. The encoder uses
the callback's final state. `OutputSpace` bounds its free pointer. When the
callback supplies a cell-prefix equation, `.framedOutput` and `.framedFault`
supply the dispatch spine's terminal equation. `framedDispatch` gives it at the
direct call used by the selected method. solcore-rs's public ERC20
(`examples/erc20-public`) exercises both forms in `Main/Selected.lean`.

## Contract results

The user project in solcore-rs's `examples/erc20` imports its generated `Sol.Main` and supplies
its fields, state updates and method specifications. `Returns.atEntry` and
`Reverts.atEntry` give the every-run forms using the load's `faultCatalog`,
frame admission and argument admission. `Tactic/Test/SecondContract.lean`
gives a field-read proof over Ownable. `solcore_function_frame L A` and
`solcore_method_frame L I M T D k` (`Tactic/Frame.lean`) give the frame of a body
prepared from library `L`, so a proofs project of any library lifts its laws the same
way; `Tactic/Test/Frame.lean` uses them over the shipped std.

`solcore_prepare` also prepares a builtin Int implementation's `fromInteger`
body directly, with the context specified by `FromIntegerMethodSelected`.
Literal dispatch to that body still awaits evaluator support.
