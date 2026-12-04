import Solcore.Prove.Load.Test.Main

/-!
# The two loaded libraries

What `Sol.Std` and `Sol.Main` hold, pinned: the counts of what loads and of what is left
out, named definitions at their positions, lookups from a position through the library's
numbering facts, and std's entries found in every program that extends std's. Each fact is
checked by the kernel on the loaded constants.
-/

namespace Solcore.Prove.Load.Test

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.TypeSystem
open Solcore.SourceSemantics

/-! ## Counts -/

example : Sol.Std.program.signatures.dataTypes.length = 34 := rfl
example : Sol.Std.program.signatures.traits.length = 53 := rfl
example : Sol.Std.program.signatures.implementations.length = 203 := rfl
example : Sol.Std.program.signatures.implRules.length = 203 := rfl
example : Sol.Std.program.signatures.functions.length = 197 := rfl
example : Sol.Std.program.signatures.contracts = [] := rfl
example : Sol.Std.program.functions.length = 115 := rfl
example : Sol.Std.program.methods.length = 248 := rfl
example : Sol.Std.leftOut.length = 131 := rfl

set_option maxRecDepth 4096 in
example : Sol.Std.names.length = 502 := rfl

example : Sol.Main.own.signatures.dataTypes.length = 1 := rfl
example : Sol.Main.own.signatures.traits = [] := rfl
example : Sol.Main.own.signatures.implementations.length = 1 := rfl
example : Sol.Main.own.signatures.functions.length = 18 := rfl
example : Sol.Main.own.functions.length = 14 := rfl
example : Sol.Main.own.methods = [] := rfl
example : Sol.Main.leftOut.length = 5 := rfl
example : Sol.Main.names.length = 21 := rfl

example : Sol.Main.program.signatures.functions.length = 197 + 18 := rfl
example : Sol.Main.program.functions.length = 115 + 14 := rfl

/-! ## What is left out -/

/--
info: 9 impl: a sum type
17 method: its impl is left out
4 impl: the builtin trait invokable
1 impl: the builtin trait Str
1 function: the builtin trait invokable
15 body: a string literal
82 body: an assembly statement
1 body: evidence taken from a superclass
1 body: refused by the writer: a string made by a call and then converted
-/
#guard_msgs in
#solcore_left_out Sol.Std summary

/--
info: body main:main.impl#SigString<DispatchNameTy_MiniERC20_run>.sigStr: a string literal
body main:main.caller: an assembly statement
body main:main.myrevert: an assembly statement
body main:main.MiniERC20.$solcore$constructor$start: an assembly statement
body main:main.MiniERC20.$solcore$dispatch$main: a use of
std:dispatch.impl#ExecMethod<Method($0,NonPayable,$1,$2,$3)>, which is left out
-/
#guard_msgs in
#solcore_left_out Sol.Main

example : Sol.Main.leftOut[1]? =
    some ("main:main.caller", "body", "an assembly statement") := rfl

/-! ## Named definitions -/

example : Sol.Std.std.ge.id = ⟨Sol.Std.module, 414⟩ := rfl
example : Sol.Main.main.MiniERC20.mint.id.moduleId = Sol.Main.module := rfl

set_option maxRecDepth 4096 in
example : Sol.Std.names[414]? = some ("std:std.ge", Sol.Std.std.ge.id) := rfl

example : Sol.Std.std.ge.signature.id = Sol.Std.std.ge.id := rfl
example : Sol.Std.std.ge.signature.scheme.predicates =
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

/-! ### At their positions -/

example : Sol.Std.program.signatures.dataTypes[7]? = some Sol.Std.std.uint256.signature := rfl
example : Sol.Std.program.signatures.traits[12]? = some Sol.Std.std.Eq.signature := rfl
example : Sol.Std.program.signatures.implementations[36]? =
    some Sol.Std.std.«impl#Eq<word>».signature := rfl
example : Sol.Std.program.signatures.implRules[36]? =
    some Sol.Std.std.«impl#Eq<word>».signature.implRule := rfl
example : Sol.Std.program.signatures.functions[109]? = some Sol.Std.std.ge.signature := rfl
example : Sol.Std.program.functions[28]? = some Sol.Std.std.ge.definition := rfl
example : Sol.Std.program.methods[34]? = some Sol.Std.std.«impl#Eq<word>».eq.definition := rfl
example : Sol.Main.own.signatures.functions[9]? = some Sol.Main.main.MiniERC20.mint.signature :=
  rfl
example : Sol.Main.own.functions[7]? = some Sol.Main.main.MiniERC20.mint.definition := rfl

/-! ## Lookups from a position -/

example : Sol.Std.std.ge.signature ∈ Sol.Std.program.signatures.functions :=
  List.mem_of_getElem? (i := 109) rfl

example : Sol.Std.program.signatures.functions.find?
      (fun candidate => decide (candidate.id = Sol.Std.std.ge.id)) =
    some Sol.Std.std.ge.signature :=
  Sol.Std.sorted.function? (index := 109) rfl

example : Sol.Std.program.functions.find?
      (fun candidate => decide (candidate.body.owner = Sol.Std.std.ge.id)) =
    some Sol.Std.std.ge.definition :=
  Sol.Std.sorted.definition? (index := 28) rfl

example : Sol.Std.program.signatures.trait? Sol.Std.std.Eq.id = some Sol.Std.std.Eq.signature :=
  Sol.Std.sorted.trait? (index := 12) rfl

example : Sol.Std.program.signatures.implementation? Sol.Std.std.«impl#Eq<word>».id =
    some Sol.Std.std.«impl#Eq<word>».signature :=
  Sol.Std.sorted.implementation? (index := 36) rfl

example : Sol.Std.program.signatures.dataType? Sol.Std.std.uint256.id =
    some Sol.Std.std.uint256.signature :=
  Sol.Std.sorted.dataType? (index := 7) rfl

/-- The same by evaluation: the kernel compares the identity with each entry before it. -/
example : Sol.Std.program.signatures.implMethod? Sol.Std.std.«impl#Eq<word>».eq.id =
    some Sol.Std.std.«impl#Eq<word>».eq.signature := rfl

/-! ### In a body -/

/-- `ge`'s first statement returns its node 1. -/
example : ∃ node, Sol.Std.std.ge.source.lookupStatement? ⟨⟨Sol.Std.std.ge.id, 0⟩⟩ = some node ∧
    node.form = .returnStmt (some ⟨⟨Sol.Std.std.ge.id, 1⟩⟩) :=
  ⟨_, Sol.Std.std.ge.numbered.lookupStatement? (index := 0) rfl, rfl⟩

/-- Node 1 is the call of `le` on nodes 3 and 4, and owns row 0 of the ledger. -/
example : ∃ node, Sol.Std.std.ge.source.lookupExpression? ⟨⟨Sol.Std.std.ge.id, 1⟩⟩ = some node ∧
    node.requirements = [⟨0⟩] ∧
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

/-! ## A library on std -/

example : Sol.Std.program.Extends Sol.Main.program := Sol.Main.extends
example : Sol.Main.program = Sol.Std.program.extend Sol.Main.own := rfl
example : Sol.Main.module ≠ Sol.Std.module := Sol.Main.module_ne

/-- What std's program finds, every program that extends it finds. -/
example (program : Program) (extend : Sol.Std.program.Extends program) :
    program.signatures.trait? Sol.Std.std.Eq.id = some Sol.Std.std.Eq.signature :=
  extend.trait? (Sol.Std.sorted.trait? (index := 12) rfl)

example (program : Program) (extend : Sol.Std.program.Extends program) :
    Sol.Std.std.ge.signature ∈ program.signatures.functions ∧
      Sol.Std.std.ge.definition ∈ program.functions ∧
      Sol.Std.std.«impl#Eq<word>».eq.definition ∈ program.methods :=
  ⟨extend.function_mem (List.mem_of_getElem? (i := 109) rfl),
    extend.definition_mem (List.mem_of_getElem? (i := 28) rfl),
    extend.method_mem (List.mem_of_getElem? (i := 34) rfl)⟩

example (program : Program) (extend : Sol.Std.program.Extends program) :
    Sol.Std.program.signatures.resolutionRules <+: program.signatures.resolutionRules :=
  extend.resolutionRules

example : Sol.Main.program.signatures.implementation? Sol.Std.std.«impl#Eq<word>».id =
    some Sol.Std.std.«impl#Eq<word>».signature :=
  Sol.Main.extends.implementation? (Sol.Std.sorted.implementation? (index := 36) rfl)

/-- One of main's own: the search passes over std's list by the modules' difference. -/
example : Sol.Main.program.signatures.functions.find?
      (fun candidate => decide (candidate.id = Sol.Main.main.MiniERC20.mint.id)) =
    some Sol.Main.main.MiniERC20.mint.signature :=
  Sorted.find?_append_own (key := ProgramFunctionSignature.id) Sol.Std.sorted.functions
    Sol.Main.sorted.functions Sol.Main.module_ne (index := 9) rfl

/-- No identity names two functions of main's program. -/
example : (Sol.Main.program.signatures.functions.map (·.id)).Nodup := by
  have nodup := Sorted.nodup_append Sol.Std.sorted.functions Sol.Main.sorted.functions
    Sol.Main.module_ne
  rwa [← List.map_append] at nodup

end Solcore.Prove.Load.Test
