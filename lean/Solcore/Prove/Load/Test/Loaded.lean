import Solcore.Prove.Load.Test.Main
import Solcore.Prove.Load.Method

/-!
# The loaded libraries

What `Sol.Prelude`, `Sol.Std` and `Sol.Main` hold: the prelude's entries, the chain of the
three programs, what is left out, named definitions at their positions, lookups from a
position through the numbering facts, std's entries found in every program that extends
std's, and the forms that all of std adds. Each fact is checked by the kernel on the loaded
constants.

Catalog positions are read with `solcore_position%` so the examples survive changes to std.
-/

-- A fact by position unfolds its list up to the position, and std's lists grow.
set_option maxRecDepth 4096

namespace Solcore.Prove.Load.Test

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem
open Solcore.SourceSemantics

/-! ## The prelude -/

example : Sol.Prelude.module = externalModule "prelude" rfl := rfl
example : Sol.Prelude.program.signatures.dataTypes = [Sol.Prelude.sum.signature] := rfl
example : Sol.Prelude.program.signatures.traits =
    [Sol.Prelude.invokable.signature, Sol.Prelude.Str.signature] := rfl
example : Sol.Prelude.program.signatures.implementations.length = Callable.initialArities.length := rfl
example : Sol.Prelude.program.signatures.implRules.length = Callable.initialArities.length := rfl
example : Sol.Prelude.program.signatures.functions = [] := rfl
example : Sol.Prelude.program.functions = [] := rfl
example : Sol.Prelude.program.methods.length = Callable.initialArities.length := rfl
example : Sol.Prelude.leftOut = [] := rfl

-- std needs only inherited invocation dictionaries.
open Lean in
run_cmd do
  let some std := (libraries.getState (← getEnv)).find? (·.namespaceName == `Sol.Std)
    | throwError "missing standard library"
  if std.library.implementations.any (fun (name, _) => name.startsWith "prelude:invokable") then
    throwError "the standard library has an invocation dictionary of its own"

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Sol.Prelude

example : Sol.Prelude.names.map (·.1) =
    ["prelude:sum", "prelude:invokable", "prelude:Str", "prelude:invokable0", "prelude:invokable1",
      "prelude:invokable2", "prelude:invokable3", "prelude:invokable4", "prelude:invokable5",
      "prelude:invokable6", "prelude:invokable7", "prelude:invokable8"] := rfl

/-- `sum<a, b>` with `inl(a)` and `inr(b)`. -/
example : Sol.Prelude.sum.signature.constructors.map
      (fun entry => (entry.name, entry.payloadTypes)) =
    [("inl", [.parameter ⟨Sol.Prelude.sum.id, 0⟩]),
      ("inr", [.parameter ⟨Sol.Prelude.sum.id, 1⟩])] := rfl

/-- `invokable<self; args, ret>` with `invoke(self, args) -> ret`. -/
example : Sol.Prelude.invokable.signature.methods.map
      (fun method => (method.name, method.parameters.map (·.type), method.returnTypes)) =
    [("invoke",
      [.parameter ⟨Sol.Prelude.invokable.id, 0⟩, .parameter ⟨Sol.Prelude.invokable.id, 1⟩],
      [.parameter ⟨Sol.Prelude.invokable.id, 2⟩])] := rfl

/-- The impl at no parameter: `invokable<fn() -> r; (), r>`. -/
example : Sol.Prelude.invokable0.signature.head =
    ⟨.declaration Sol.Prelude.invokable.id,
      .function (.constructor (.builtin .unit)) (.parameter ⟨Sol.Prelude.invokable0.id, 0⟩),
      [.constructor (.builtin .unit), .parameter ⟨Sol.Prelude.invokable0.id, 0⟩]⟩ := rfl

/-- The impl at three parameters: `invokable<fn(a, b, c) -> r; (a, (b, c)), r>`. -/
example : Sol.Prelude.invokable3.signature.head =
    ⟨.declaration Sol.Prelude.invokable.id,
      .function
        (.product (.parameter ⟨Sol.Prelude.invokable3.id, 0⟩)
          (.product (.parameter ⟨Sol.Prelude.invokable3.id, 1⟩)
            (.parameter ⟨Sol.Prelude.invokable3.id, 2⟩)))
        (.parameter ⟨Sol.Prelude.invokable3.id, 3⟩),
      [.product (.parameter ⟨Sol.Prelude.invokable3.id, 0⟩)
          (.product (.parameter ⟨Sol.Prelude.invokable3.id, 1⟩)
            (.parameter ⟨Sol.Prelude.invokable3.id, 2⟩)),
        .parameter ⟨Sol.Prelude.invokable3.id, 3⟩]⟩ := rfl

example : Sol.Prelude.invokable3.signature.methods = [Sol.Prelude.invokable3.invoke.signature] :=
  rfl

/-- The calls in a body: the number of arguments of each, with `true` for an indirect one. -/
def calls (source : TypedSource) : List (Nat × Bool) :=
  source.nodes.filterMap fun
    | .expression { form := .call _ arguments (.indirect _), .. } => some (arguments.length, true)
    | .expression { form := .call _ arguments _, .. } => some (arguments.length, false)
    | _ => none

/-- An impl's `invoke` calls `self` at its arguments, an indirect call. -/
example : calls Sol.Prelude.invokable0.invoke.source = [(0, true)] := rfl
example : calls Sol.Prelude.invokable1.invoke.source = [(1, true)] := rfl
example : calls Sol.Prelude.invokable3.invoke.source = [(3, true)] := rfl

/-! ## The chain of programs -/

example : Sol.Std.program = Sol.Prelude.program.extend Sol.Std.own := rfl
example : Sol.Main.program = Sol.Std.program.extend Sol.Main.own := rfl
example : Sol.Prelude.program.Extends Sol.Std.program := Sol.Std.extends
example : Sol.Std.program.Extends Sol.Main.program := Sol.Main.extends
example : Sol.Prelude.program.Extends Sol.Main.program :=
  Sol.Std.extends.trans Sol.Main.extends

example : Sol.Std.module ≠ Sol.Prelude.module := Sol.Std.module_ne
example : Sol.Main.module ≠ Sol.Std.module := Sol.Main.module_ne
example : ProgramSorted Sol.Prelude.module Sol.Prelude.program := Sol.Prelude.sorted
example : ProgramSorted Sol.Std.module Sol.Std.own := Sol.Std.sorted
example : ProgramSorted Sol.Main.module Sol.Main.own := Sol.Main.sorted
example : ProgramApart Sol.Std.module Sol.Prelude.program := Sol.Std.apart
example : ProgramApart Sol.Main.module Sol.Std.program := Sol.Main.apart
example : ProgramDistinct Sol.Std.program := Sol.Std.distinct

/-- No identity names two functions of main's program. -/
example : (Sol.Main.program.signatures.functions.map (·.id)).Nodup :=
  Sol.Main.distinct.functions

example : Sol.Std.own.signatures.contracts = [] := rfl
example : Sol.Main.own.signatures.traits = [] := rfl
example : Sol.Main.own.methods =
    [Sol.Main.main.«impl#SigString<DispatchNameTy_MiniERC20_run>».sigStr.definition] := rfl

/-! ## What is left out -/

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Sol.Std

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Sol.Main

/-! ## Std's string definitions -/

open Solcore.Prove.Determinism in
example : FaultCatalog Sol.Std.program ∧ FaultCatalog Sol.Main.program :=
  ⟨Sol.Std.faultCatalog, Sol.Main.faultCatalog⟩

example : Sol.Prelude.Str.signature.methods.map
    (fun m => (m.name, m.parameters.map (·.type), m.returnTypes)) =
    [("fromString", [Ty.string], [.parameter ⟨Sol.Prelude.Str.id, 0⟩])] := rfl

open Sol.Std.std in
example : «impl#Str<Error>».signature.head =
    ⟨.declaration Sol.Prelude.Str.id, Ty.nominal Error.id [], []⟩ ∧
    «impl#Str<Error>».fromString.signature.traitMethod = ⟨Sol.Prelude.Str.id, 0⟩ := ⟨rfl, rfl⟩

private def wrapsParameters (op : StringPrim) (body : BodyDefinition) : Bool := Id.run do
  let .statement ret :: .expression prim :: refs := body.source.nodes | return false
  let inputs := body.source.inputs
  let args := refs.filterMap fun | .expression e => some e.id | _ => none
  return body.source.roots == [.statement ret.id] && ret.form == .returnStmt (some prim.id) &&
    prim.form == .stringPrim op args && prim.type == op.result && body.resultType == op.result &&
    body.solvedRequirements.isEmpty && inputs.map (·.scheme.body) == op.inputs &&
    refs.length == inputs.length && (refs.zip inputs).all fun
      | (.expression e, b) =>
          e.form == .reference b.name (.local b.id) && e.type == b.scheme.body && b.comptime
      | _ => false

open Sol.Std.std in
example : [(.concat, concatLit.definition), (.length, strlenLit.definition),
    (.keccak, keccakLit.definition), (.keccakWord, keccakWordLit.definition),
    (.revert, revertLit.definition)].all (fun (op, f) => wrapsParameters op f.body) = true := rfl

open Sol.Std.std in
/-- The loaded addition method calls the ordinary concatenation declaration. -/
example : (do
    let .expression call ← «impl#Add<string>».add.source.nodes[1]? | none
    let .call callee [_, _] (.declaration inst) := call.form | none
    let .expression ref ← «impl#Add<string>».add.source.nodes[callee.occurrence.index]? | none
    let .reference _ (.declaration target) := ref.form | none
    return (inst.declaration, target.declaration)) = some (concatLit.id, concatLit.id) := rfl

open Sol.Std.std Sol.Std.dispatch in
example : («impl#ABITypeString<($0,$1)>».typeStr.requirements.filter fun row =>
    row.evidence == .implementation (.byImpl ⟨.declaration Add.id, Ty.string, []⟩
      (.declaration «impl#Add<string>».id) [])).length = 2 := rfl

open Sol.Std.std in
/-- The explicit conversion inside Error.Msg consumes the actual string parameter once. -/
example : (do
    let [.statement _, .expression msg, .expression mem, .expression alloc, .expression s] :=
      «impl#Str<Error>».fromString.source.nodes | none
    let .constructor msgCtor [memId] := msg.form | none
    let .constructor memCtor [allocId] := mem.form | none
    let .stringPrim .allocWord [sId] := alloc.form | none
    let .reference "s" (.local binder) := s.form | none
    return msgCtor.constructor == ⟨Error.id, 2⟩ && memCtor.constructor == ⟨memory.id, 0⟩ &&
      memCtor.resultType == Ty.nominal memory.id [Ty.string] && memCtor.payloadTypes == [Ty.word] &&
      (memId, allocId, sId) == (mem.id, alloc.id, s.id) && s.type == Ty.string &&
      binder == ⟨«impl#Str<Error>».id, 0⟩) = some true := rfl

/-! ## The ERC20 contract -/

open Sol.Main.main.MiniERC20 in
example : Sol.Main.contracts = [contract] ∧
    contract.sourceFunction? "approve" = some approve.id ∧
    contract.methods = [⟨"run", run.id, "0xc0406226", "run()", false⟩] ∧
    contract.constructor = some constructor.id ∧
    contract.deploy = «$solcore$constructor$start».id ∧
    contract.runtime = some «$solcore$dispatch$main».id ∧ contract.fallback = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Sol.Main.main.MiniERC20 in
example :
    let addr := Ty.nominal Sol.Std.std.address.id []
    let uint := Ty.nominal Sol.Std.std.uint256.id []
    let mapping := fun k v => Ty.nominal Sol.Std.std.mapping.id [k, v]
    contract.fields =
      [⟨"reserved", .word, reserved.ref.id⟩, ⟨"owner", addr, owner.ref.id⟩,
       ⟨"decimals", uint, decimals.ref.id⟩, ⟨"totalSupply", uint, totalSupply.ref.id⟩,
       ⟨"balances", mapping addr uint, balances.ref.id⟩,
       ⟨"allowance", mapping addr (mapping addr uint), allowance.ref.id⟩] := rfl

open Sol.Main.main.MiniERC20 in
example : ["reserved", "owner", "decimals", "totalSupply", "balances", "allowance"].map
    contract.fieldIndex? = [some 0, some 1, some 2, some 3, some 4, some 5] := rfl

/-! ## Named definitions -/

example : Sol.Std.std.ge.id.moduleId = Sol.Std.module := rfl
example : Sol.Main.main.MiniERC20.mint.id.moduleId = Sol.Main.module := rfl

example : Sol.Std.std.ge.signature.id = Sol.Std.std.ge.id := rfl
example : Sol.Std.std.ge.signature.declaredPredicates =
    [⟨.declaration Sol.Std.std.Ord.id, .parameter ⟨Sol.Std.std.ge.id, 0⟩, []⟩] := rfl
example : Sol.Std.std.ge.definition.body.owner = Sol.Std.std.ge.id := rfl
example : Sol.Std.std.ge.definition.body.source = Sol.Std.std.ge.source := rfl
example : Sol.Std.std.ge.definition.body.solvedRequirements = Sol.Std.std.ge.requirements := rfl

example : Sol.Std.std.«impl#Eq<word>».signature.head =
    ⟨.declaration Sol.Std.std.Eq.id, .constructor (.builtin .word), []⟩ := rfl
example : Sol.Std.std.«impl#Eq<word>».signature.methods =
    [Sol.Std.std.«impl#Eq<word>».eq.signature] := rfl
example : Sol.Std.std.«impl#Eq<word>».eq.definition.id = Sol.Std.std.«impl#Eq<word>».eq.id := rfl
example : Sol.Std.std.«impl#Eq<word>».eq.definition.body.owner =
    Sol.Std.std.«impl#Eq<word>».id := rfl

/-- A definition of a module under another is named by the module's path, its entry by the
name alone, and its identity is of the library's one module. -/
example : Sol.Std.unchecked.unsigned.nonZeroDivisor.signature.name = "nonZeroDivisor" := rfl
example : Sol.Std.unchecked.unsigned.nonZeroDivisor.id.moduleId = Sol.Std.module := rfl
example : Sol.Std.unchecked.signed.«impl#UncheckedAdd<int256>».add.definition.id =
    Sol.Std.unchecked.signed.«impl#UncheckedAdd<int256>».add.id := rfl

/-! ### At their positions -/

example : Sol.Std.own.signatures.dataTypes[solcore_position% Sol.Std.std.uint256.signature]? =
    some Sol.Std.std.uint256.signature := rfl
example : Sol.Std.own.signatures.traits[solcore_position% Sol.Std.std.Eq.signature]? =
    some Sol.Std.std.Eq.signature := rfl
example : Sol.Std.own.signatures.implementations[
      solcore_position% Sol.Std.std.«impl#Eq<word>».signature]? =
    some Sol.Std.std.«impl#Eq<word>».signature := rfl
example : Sol.Std.own.signatures.implRules[
      solcore_position% Sol.Std.std.«impl#Eq<word>».signature]? =
    some Sol.Std.std.«impl#Eq<word>».signature.implRule := rfl
example : Sol.Std.own.signatures.functions[solcore_position% Sol.Std.std.ge.signature]? =
    some Sol.Std.std.ge.signature := rfl
example : Sol.Std.own.functions[solcore_position% Sol.Std.std.ge.definition]? =
    some Sol.Std.std.ge.definition := rfl
example : Sol.Std.own.methods[solcore_position% Sol.Std.std.«impl#Eq<word>».eq.definition]? =
    some Sol.Std.std.«impl#Eq<word>».eq.definition := rfl
example : Sol.Main.own.functions[solcore_position% Sol.Main.main.MiniERC20.mint.definition]? =
    some Sol.Main.main.MiniERC20.mint.definition := rfl

/-! ## Lookups from a position -/

example : Sol.Std.std.ge.signature ∈ Sol.Std.program.signatures.functions :=
  Program.function_mem_extend
    (List.mem_of_getElem? (i := solcore_position% Sol.Std.std.ge.signature) rfl)

example : Sol.Std.program.signatures.functions.find?
      (fun candidate => decide (candidate.id = Sol.Std.std.ge.id)) =
    some Sol.Std.std.ge.signature :=
  Sol.Std.sorted.function?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.ge.signature) rfl

example : Sol.Std.program.functions.find?
      (fun candidate => decide (candidate.body.owner = Sol.Std.std.ge.id)) =
    some Sol.Std.std.ge.definition :=
  Sol.Std.sorted.definition?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.ge.definition) rfl

example : Sol.Std.program.signatures.trait? Sol.Std.std.Eq.id = some Sol.Std.std.Eq.signature :=
  Sol.Std.sorted.trait?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.Eq.signature) rfl

example : Sol.Std.program.signatures.implementation? Sol.Std.std.«impl#Eq<word>».id =
    some Sol.Std.std.«impl#Eq<word>».signature :=
  Sol.Std.sorted.implementation?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.«impl#Eq<word>».signature) rfl

example : Sol.Std.program.signatures.dataType? Sol.Std.std.uint256.id =
    some Sol.Std.std.uint256.signature :=
  Sol.Std.sorted.dataType?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.uint256.signature) rfl

/-- The prelude's entries are the first of std's program. -/
example : Sol.Std.program.signatures.dataType? Sol.Prelude.sum.id =
    some Sol.Prelude.sum.signature :=
  Sol.Std.extends.dataType? (Sol.Prelude.sorted.dataType? (index := 0) rfl)

example : Sol.Std.program.signatures.trait? Sol.Prelude.invokable.id =
    some Sol.Prelude.invokable.signature :=
  Sol.Std.extends.trait? (Sol.Prelude.sorted.trait? (index := 0) rfl)

/-! ### In a body -/

/- The proof layer reads the terms through the public node projection. -/
open Lean Meta in
run_meta do
  let terms ← nodeTerms ``Sol.Std.opcodes.add.source
  unless terms.size == 4 && terms[1]!.isAppOf ``Node.statement do
    throwError "expected the assembly statement at occurrence 1 of add"

open Sol.Std.opcodes.add in
example : source.lookupNode? ⟨source.owner, 1⟩ = some (.statement {
    id := ⟨⟨id, 1⟩⟩, span := emptySpan, type := .unit,
    form := .assembly [⟨id, 0⟩, ⟨id, 1⟩, ⟨id, 2⟩]
      (.cons (.assign [.source 2] (.call (.opcode .add)
        (.cons (.var (.source 0)) (.cons (.var (.source 1)) .nil)))) .nil) }) := by
  rw [numbered.lookupNode?_eq_getElem?]
  rfl

open Sol.Std.std in
/-- An indexed entry rewrites dispatch in an arbitrary extension of std. -/
example {p : Program} (ext : Sol.Std.program.Extends p) :
    Eval.methodEntry? p «impl#Eq<word>».signature.head «impl#Eq<word>».id "eq" =
      some ⟨«impl#Eq<word>».signature, Eq.signature,
        «impl#Eq<word>».eq.signature, «impl#Eq<word>».eq.definition⟩ :=
  MethodIndex.methodEntry?_of_extends
    (i := solcore_method_index% «impl#Eq<word>».eq.definition) ext Sol.Std.distinct rfl

/-- `ge`'s first statement returns its node 1. -/
example : ∃ node, Sol.Std.std.ge.source.lookupStatement? ⟨⟨Sol.Std.std.ge.id, 0⟩⟩ = some node ∧
    node.form = .returnStmt (some ⟨⟨Sol.Std.std.ge.id, 1⟩⟩) :=
  ⟨_, Sol.Std.std.ge.numbered.lookupStatement? (index := 0) rfl, rfl⟩

/-- Node 1 is the call of `le` on nodes 3 and 4, and owns rows 0 and 1 of the ledger. -/
example : ∃ node, Sol.Std.std.ge.source.lookupExpression? ⟨⟨Sol.Std.std.ge.id, 1⟩⟩ = some node ∧
    node.requirements = [⟨0⟩, ⟨1⟩] ∧
    ∃ resolution, node.form =
      .call ⟨⟨Sol.Std.std.ge.id, 2⟩⟩ [⟨⟨Sol.Std.std.ge.id, 3⟩⟩, ⟨⟨Sol.Std.std.ge.id, 4⟩⟩]
        (.declaration resolution) ∧
      resolution.declaration = Sol.Std.std.le.id :=
  ⟨_, Sol.Std.std.ge.numbered.lookupExpression? (index := 1) rfl, rfl, _, rfl, rfl⟩

/-- Row 0 is `Ord` of `ge`'s type parameter, by the function's own assumption. -/
example : ∃ row, Sol.Std.std.ge.requirements.find? (fun candidate => decide (candidate.id = ⟨0⟩)) =
      some row ∧
    row.predicate = ⟨.declaration Sol.Std.std.Ord.id, .parameter ⟨Sol.Std.std.ge.id, 0⟩, []⟩ ∧
    row.evidence = .assumption row.predicate :=
  ⟨_, Sol.Std.std.ge.numbered.findRequirement (index := 0) rfl, rfl, rfl⟩

/-- Evidence by an impl names the impl's identity: `Eq` of `uint256` compares the words by
`Eq` of `word`. -/
example : ∃ row, Sol.Std.std.«impl#Eq<uint256>».eq.requirements.find?
        (fun candidate => decide (candidate.id = ⟨0⟩)) = some row ∧
    row.evidence = .implementation (.byImpl
      ⟨.declaration Sol.Std.std.Eq.id, .constructor (.builtin .word), []⟩
      (.declaration Sol.Std.std.«impl#Eq<word>».id) []) :=
  ⟨_, Sol.Std.std.«impl#Eq<uint256>».eq.numbered.findRequirement (index := 0) rfl, rfl⟩

/-! ## Superclasses

A list of assumptions is closed: the written ones, then the superclasses they imply. An
impl assumes its closed list and then its head's superclasses, and evidence by it has a
premise for each. -/

/-- A trait's superclasses are its `where` predicates. -/
example : Sol.Std.std.Ord.signature.wherePredicates =
    [⟨.declaration Sol.Std.std.Eq.id, .parameter ⟨Sol.Std.std.Ord.id, 0⟩, []⟩] := rfl

/-- `ge` is written with `Ord`; its callers prove `Eq` too. -/
example : Sol.Std.std.ge.signature.scheme.predicates =
    [⟨.declaration Sol.Std.std.Ord.id, .parameter ⟨Sol.Std.std.ge.id, 0⟩, []⟩,
      ⟨.declaration Sol.Std.std.Eq.id, .parameter ⟨Sol.Std.std.ge.id, 0⟩, []⟩] := rfl

/-- So its call of `le` has a second row: `Eq`, the superclass of `ge`'s assumption, by the
assumption of it. -/
example : ∃ row, Sol.Std.std.ge.requirements.find? (fun candidate => decide (candidate.id = ⟨1⟩)) =
      some row ∧
    row.predicate = ⟨.declaration Sol.Std.std.Eq.id, .parameter ⟨Sol.Std.std.ge.id, 0⟩, []⟩ ∧
    row.evidence = .assumption row.predicate :=
  ⟨_, Sol.Std.std.ge.numbered.findRequirement (index := 1) rfl, rfl, rfl⟩

/-- An impl of `Ord` written without assumptions assumes its head's superclass. -/
example : Sol.Std.std.«impl#Ord<word>».signature.declaredWherePredicates = [] ∧
    Sol.Std.std.«impl#Ord<word>».signature.wherePredicates =
      [⟨.declaration Sol.Std.std.Eq.id, .constructor (.builtin .word), []⟩] := ⟨rfl, rfl⟩

/-- Evidence by it has the premise the impl's `supers` give, and a use that asks for `Ord`
and so for `Eq` gets that premise as the second row: `do_exec` compares two words by `lt`. -/
example : ∃ first second,
    Sol.Std.dispatch.do_exec.requirements.find?
      (fun candidate => decide (candidate.id = ⟨0⟩)) = some first ∧
    Sol.Std.dispatch.do_exec.requirements.find?
      (fun candidate => decide (candidate.id = ⟨1⟩)) = some second ∧
    second.evidence = .implementation (.byImpl
      ⟨.declaration Sol.Std.std.Eq.id, .constructor (.builtin .word), []⟩
      (.declaration Sol.Std.std.«impl#Eq<word>».id) []) ∧
    first.evidence = .implementation (.byImpl
      ⟨.declaration Sol.Std.std.Ord.id, .constructor (.builtin .word), []⟩
      (.declaration Sol.Std.std.«impl#Ord<word>».id)
      [.byImpl ⟨.declaration Sol.Std.std.Eq.id, .constructor (.builtin .word), []⟩
        (.declaration Sol.Std.std.«impl#Eq<word>».id) []]) :=
  ⟨_, _, Sol.Std.dispatch.do_exec.numbered.findRequirement (index := 0) rfl,
    Sol.Std.dispatch.do_exec.numbered.findRequirement (index := 1) rfl, rfl, rfl⟩

/-- `Ord` of a pair: the two written assumptions, their superclasses, the head's. -/
example : Sol.Std.std.«impl#Ord<($0,$1)>».signature.wherePredicates =
    let first : Ty := .parameter ⟨Sol.Std.std.«impl#Ord<($0,$1)>».id, 0⟩
    let second : Ty := .parameter ⟨Sol.Std.std.«impl#Ord<($0,$1)>».id, 1⟩
    [⟨.declaration Sol.Std.std.Ord.id, first, []⟩, ⟨.declaration Sol.Std.std.Ord.id, second, []⟩,
      ⟨.declaration Sol.Std.std.Eq.id, first, []⟩, ⟨.declaration Sol.Std.std.Eq.id, second, []⟩,
      ⟨.declaration Sol.Std.std.Eq.id, .product first second, []⟩] := rfl

/-- Its `gt` compares the first parts by `Eq`, which the document writes as the superclass
of the impl's first assumption: the assumption of `Eq`. -/
example : ∃ row, Sol.Std.std.«impl#Ord<($0,$1)>».gt.requirements.find?
        (fun candidate => decide (candidate.id = ⟨1⟩)) = some row ∧
    row.predicate = ⟨.declaration Sol.Std.std.Eq.id,
      .parameter ⟨Sol.Std.std.«impl#Ord<($0,$1)>».id, 0⟩, []⟩ ∧
    row.evidence = .assumption row.predicate :=
  ⟨_, Sol.Std.std.«impl#Ord<($0,$1)>».gt.numbered.findRequirement (index := 1) rfl, rfl, rfl⟩

/-- `Num`'s impl is written with the six predicates that are `Num`'s superclasses, so each
is assumed twice: as written, and as the head's superclass. -/
example : Sol.Std.std.«impl#Num<$0>».signature.declaredWherePredicates.length = 6 ∧
    Sol.Std.std.«impl#Num<$0>».signature.wherePredicates =
      Sol.Std.std.«impl#Num<$0>».signature.declaredWherePredicates ++
        Sol.Std.std.«impl#Num<$0>».signature.declaredWherePredicates := ⟨rfl, rfl⟩

/-! ## A library on std -/

/-- What std's program finds, every program that extends it finds. -/
example (program : Program) (extend : Sol.Std.program.Extends program) :
    program.signatures.trait? Sol.Std.std.Eq.id = some Sol.Std.std.Eq.signature :=
  extend.trait? (Sol.Std.sorted.trait?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.Eq.signature) rfl)

/-- And what the prelude's finds. -/
example (program : Program) (extend : Sol.Std.program.Extends program) :
    program.signatures.trait? Sol.Prelude.invokable.id = some Sol.Prelude.invokable.signature :=
  (Sol.Std.extends.trans extend).trait? (Sol.Prelude.sorted.trait? (index := 0) rfl)

example (program : Program) (extend : Sol.Std.program.Extends program) :
    Sol.Std.std.ge.signature ∈ program.signatures.functions ∧
      Sol.Std.std.ge.definition ∈ program.functions ∧
      Sol.Std.std.«impl#Eq<word>».eq.definition ∈ program.methods :=
  ⟨extend.function_mem (Program.function_mem_extend
      (List.mem_of_getElem? (i := solcore_position% Sol.Std.std.ge.signature) rfl)),
    extend.definition_mem (Program.definition_mem_extend
      (List.mem_of_getElem? (i := solcore_position% Sol.Std.std.ge.definition) rfl)),
    extend.method_mem (Program.method_mem_extend
      (List.mem_of_getElem?
        (i := solcore_position% Sol.Std.std.«impl#Eq<word>».eq.definition) rfl))⟩

example (program : Program) (extend : Sol.Std.program.Extends program) :
    Sol.Std.program.signatures.resolutionRules <+: program.signatures.resolutionRules :=
  extend.resolutionRules

example : Sol.Main.program.signatures.implementation? Sol.Std.std.«impl#Eq<word>».id =
    some Sol.Std.std.«impl#Eq<word>».signature :=
  Sol.Main.extends.implementation? (Sol.Std.sorted.implementation?_extend Sol.Std.apart
    (index := solcore_position% Sol.Std.std.«impl#Eq<word>».signature) rfl)

/-- One of main's own: the search passes over the lists of the two libraries under it. -/
example : Sol.Main.program.signatures.functions.find?
      (fun candidate => decide (candidate.id = Sol.Main.main.MiniERC20.mint.id)) =
    some Sol.Main.main.MiniERC20.mint.signature :=
  Sol.Main.sorted.function?_extend Sol.Main.apart
    (index := solcore_position% Sol.Main.main.MiniERC20.mint.signature) rfl

/-- The contract's dispatch loads: it uses std's impls that assume `invokable`. -/
example : Sol.Main.main.MiniERC20.«$solcore$dispatch$main».definition ∈
    Sol.Main.program.functions :=
  Program.definition_mem_extend (List.mem_of_getElem?
    (i := solcore_position% Sol.Main.main.MiniERC20.«$solcore$dispatch$main».definition) rfl)

/-! ## The forms all of std adds -/

/-- A sum type is the prelude's data type at its two arguments. -/
example : Sol.Std.std.«impl#Eq<sum($0,$1)>».signature.head =
    ⟨.declaration Sol.Std.std.Eq.id,
      .application
        (.application (.constructor (.declaration Sol.Prelude.sum.id))
          (.parameter ⟨Sol.Std.std.«impl#Eq<sum($0,$1)>».id, 0⟩))
        (.parameter ⟨Sol.Std.std.«impl#Eq<sum($0,$1)>».id, 1⟩),
      []⟩ := rfl

/-- The constructors a body builds values with, and the number of arguments of each. -/
def constructions (source : TypedSource) : List (ProgramDataConstructorId × Nat) :=
  source.nodes.filterMap fun
    | .expression { form := .constructor instantiation arguments, .. } =>
        some (instantiation.constructor, arguments.length)
    | _ => none

/-- `inl` and `inr` are the constructors of `sum`. -/
example : constructions Sol.Std.StorageGeneric.«impl#StorageType<sum($0,$1)>».load.source =
    [(⟨Sol.Prelude.sum.id, 0⟩, 1), (⟨Sol.Prelude.sum.id, 1⟩, 1)] := rfl

/-- The method calls of `invoke` in a body: the trait, the number of arguments, the rows. -/
def invocations (source : TypedSource) :
    List (Resolved.DeclarationId × Nat × List RequirementId) :=
  source.nodes.filterMap fun
    | .expression { form := .methodCall trait "invoke" _ arguments, requirements, .. } =>
        some (trait, arguments.length, requirements)
    | _ => none

/-- `do_exec` calls its parameter `fn` through `invokable`: the method `invoke` of the
prelude's trait on the callee and the one argument, by row 9 of the ledger. -/
example : invocations Sol.Std.dispatch.do_exec.source =
    [(Sol.Prelude.invokable.id, 2, [⟨9⟩])] := rfl

/-- Row 9 is the function's own assumption `fn : invokable<args, rets>`. -/
example : ∃ row, Sol.Std.dispatch.do_exec.requirements.find?
        (fun candidate => decide (candidate.id = ⟨9⟩)) = some row ∧
    row.predicate = ⟨.declaration Sol.Prelude.invokable.id,
      .parameter ⟨Sol.Std.dispatch.do_exec.id, 2⟩,
      [.parameter ⟨Sol.Std.dispatch.do_exec.id, 0⟩, .parameter ⟨Sol.Std.dispatch.do_exec.id, 1⟩]⟩ ∧
    row.evidence = .assumption row.predicate ∧
    Sol.Std.dispatch.do_exec.signature.scheme.predicates[0]? = some row.predicate :=
  ⟨_, Sol.Std.dispatch.do_exec.numbered.findRequirement (index := 9) rfl, rfl, rfl, rfl⟩

/-- A local of a type with one value, declared without an initializer, has that value:
`let prx : Proxy<…>;` in `newArray` is `Proxy`'s constructor. -/
example : ∃ statement binder value instantiation,
    Sol.Std.std.newArray.source.lookupStatement? ⟨⟨Sol.Std.std.newArray.id, 0⟩⟩ =
      some statement ∧
    statement.form = .letDecl binder (some ⟨⟨Sol.Std.std.newArray.id, 1⟩⟩) ∧
    binder.name = "prx" ∧
    Sol.Std.std.newArray.source.lookupExpression? ⟨⟨Sol.Std.std.newArray.id, 1⟩⟩ = some value ∧
    value.form = .constructor instantiation [] ∧
    instantiation.constructor = ⟨Sol.Std.std.Proxy.id, 0⟩ :=
  ⟨_, _, _, _, Sol.Std.std.newArray.numbered.lookupStatement? (index := 0) rfl, rfl, rfl,
    Sol.Std.std.newArray.numbered.lookupExpression? (index := 1) rfl, rfl, rfl⟩

/-- A struct's field read is the member at the field's position: `x.value` in `rep`. -/
example : ∃ node, Sol.Std.signed.«impl#Typedef<int8,word>».rep.source.lookupExpression?
      ⟨⟨Sol.Std.signed.«impl#Typedef<int8,word>».id, 1⟩⟩ = some node ∧
    node.form = .member ⟨⟨Sol.Std.signed.«impl#Typedef<int8,word>».id, 2⟩⟩ "value" 0 :=
  ⟨_, Sol.Std.signed.«impl#Typedef<int8,word>».rep.numbered.lookupExpression? (index := 1) rfl,
    rfl⟩

/-- A match over two scrutinees is a match on their tuple, which keeps its parts. -/
example : ∃ statement resolution scrutinee,
    Sol.Std.std.and.source.lookupStatement? ⟨⟨Sol.Std.std.and.id, 0⟩⟩ = some statement ∧
    statement.form = .matchWith resolution ∧
    resolution.scrutinee = ⟨⟨Sol.Std.std.and.id, 1⟩⟩ ∧
    resolution.parts = [⟨⟨Sol.Std.std.and.id, 2⟩⟩, ⟨⟨Sol.Std.std.and.id, 3⟩⟩] ∧
    Sol.Std.std.and.source.lookupExpression? ⟨⟨Sol.Std.std.and.id, 1⟩⟩ = some scrutinee ∧
    scrutinee.form = .tuple [⟨⟨Sol.Std.std.and.id, 2⟩⟩, ⟨⟨Sol.Std.std.and.id, 3⟩⟩] :=
  ⟨_, _, _, Sol.Std.std.and.numbered.lookupStatement? (index := 0) rfl, rfl, rfl, rfl,
    Sol.Std.std.and.numbered.lookupExpression? (index := 1) rfl, rfl⟩

/-- The number of `for` loops in a body. -/
def loops (source : TypedSource) : Nat :=
  (source.nodes.filter fun
    | .statement { form := .forLoop .., .. } => true
    | _ => false).length

example : loops Sol.Std.std.clearStorageSlots.source = 1 := rfl

/-- The builtin functions a body calls. -/
def builtinCalls (source : TypedSource) : List BuiltinFunctionId :=
  source.nodes.filterMap fun
    | .expression { form := .call _ _ (.builtinFunction function), .. } => some function
    | _ => none

/-- The comptime integers' operations are the semantics' builtin functions. -/
example : builtinCalls Sol.Std.std.«impl#Add<integer>».add.source = [.integerAdd] := rfl
example : builtinCalls Sol.Std.std.«impl#Eq<integer>».eq.source = [.integerEq] := rfl

end Solcore.Prove.Load.Test
