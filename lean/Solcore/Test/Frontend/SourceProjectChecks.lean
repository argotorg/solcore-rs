import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace
import Solcore.Prove.Load.NativeNames
import Lean.Elab.Command

/-!
# A project checked after std

std is checked alone and a project after it (`FullSourceChecking.checkProject`). The project's
headers formed after std's catalog (`appendedHeaders`) are those formed over the whole program at
once, in the same order, with a project trait under std's and a project implementation of std's
traits; a project implementation that overlaps one of std's is refused with the same errors.
The prelude's hooks: statements checked before a body's come first among its roots, the body
sees its parameters after them, and a guide runs before the body is finished.

A module that sees `Generic` derives an implementation for each of its data types with a
constructor, as the compiler names it (`Box.impl#Generic`): a product of one constructor's fields,
and `sum`s over several constructors, one with no fields among them. The bodies are checked with
std's, and calls select them.

A project's export list that writes a name twice is refused at its headers with SC0124, as the
whole program's; a contract whose generated code finds a project's definition under one of std's
names is refused with SC0239, with its other refusals, and the report gives its place.

An implementation whose condition is not smaller than its head is refused with SC0213 as written,
and one of std's trait for std's type with SC0246; each is formed as a derived declaration, one
past its module's written items, which is not listed as a `Generic` one: the compiler never checks
the conditions or the place of the implementations it derives.

A program checked as one with std and as a project after std has the same outcome both ways. A
data type that contains itself is refused with SC0261, directly, through std's type's stored
parameter or in a contract; a constructor argument of `comptime` type with SC0258 at the top. A
superclass that two givens reach is accepted, and a premise that two givens solve with different
arguments refused. A default that an open goal takes is refused when another default could take
it over once the type parameters are instantiated, and not when that default's condition cannot
hold. An implementation whose superclass rests on a default that another default could take over
once its type parameters are known is refused where it is declared, and accepted when its premise
makes the other default apply, and one whose superclass two of its premises reach is accepted. A
project file that the entry does not import is neither checked
nor kept. Two public
methods whose selectors collide are refused with SC0235 at the second, related to the first. A
written implementation over a function type that requires itself is refused with SC0213, with no
parameter or two and through an alias. A function type renamed where it is imported keeps its two
parameters.
-/

open Solcore Solcore.Frontend Solcore.TypeSystem Solcore.Frontend.SourceInference

namespace Solcore.Test.SourceProjectChecks

private def standard := "pragma solcore;
 export { string, Eq, Ord, Box, same, Size };
 enum string {}
 trait Eq<a> { function eq(x: a, y: a) returns (word); }
 trait Ord<a> where a: Eq { function gt(x: a, y: a) returns (word); }
 enum Box<t> { Box(t) }
 impl Eq<word> { function eq(x: word, y: word) returns (word) { return 1; } }
 impl<t> Eq<Box<t>> where t: Eq { function eq(x: Box<t>, y: Box<t>) returns (word) { return 1; } }
 function same<a>(x: a, y: a) returns (word) where a: Ord { return Ord.gt(x, y); }
 trait Size<a> { function size(x: a) returns (word); }
 default impl<a> Size<a> { function size(x: a) returns (word) { return 1; } }"

/-- std's `dispatch` module, with each name a contract's generated code spells
(`SourceChecks.GeneratedNames`), so that a contract that imports it meets the later checks. -/
private def dispatch := "pragma solcore;
 import * from std;
 export { Proxy(*), NonPayable, Payable, Contract(*), Fallback(*), Method(*), RunContract,
   SigString, fallback_default_implementation };
 enum Proxy<t> { Proxy }
 enum NonPayable {}
 enum Payable {}
 enum Contract<m, f> { Contract(m, f) }
 enum Fallback<p, f> { Fallback(p, f) }
 enum Method<n, f> { Method(n, f) }
 trait RunContract<c> { function exec(x: c); }
 trait SigString<t> { function sigString(x: Proxy<t>) returns (string); }
 function fallback_default_implementation() {}"

/-- The test std's files. -/
private def standardFiles : List Workspace.RawSourceFile :=
  [⟨"std.sol", standard⟩, ⟨"dispatch.sol", dispatch⟩]

private def project := "pragma solcore;
 import * from std;
 enum Pair { Pair(word, word) }
 trait Shape<a> where a: Ord { function area(x: a) returns (word); }
 impl Eq<Pair> { function eq(x: Pair, y: Pair) returns (word) { return 0; } }
 impl Ord<Pair> { function gt(x: Pair, y: Pair) returns (word) { return 0; } }
 impl Shape<Pair> { function area(x: Pair) returns (word) { return 0; } }
 function viaSame(x: Pair) returns (word) { return same(x, x); }
 function ordered<a>(x: a) returns (word) where a: Shape { return Shape.area(x); }
 function keep(x: word) returns (word) { return x; }
 function lead() { let k: word = 5; }"

/-- The same project with an implementation that std's `Eq<word>` overlaps. -/
private def overlapping := project ++ "
 impl Eq<word> { function eq(x: word, y: word) returns (word) { return 0; } }"

/-- std checked alone, the project's own environment, its entry, and the whole environment. -/
private def setup (source : String) :
    Except String (CheckedProgram × ProgramEnvironment × Workspace.ModuleId × ProgramEnvironment) := do
  let lib ← (StandardWorkspace.prepareStandard standardFiles).mapError reprStr
  let (env, root) ← lib.environment
  let std ← (FullSourceChecking.checkEnvironment env root).mapError reprStr
  let (workspace, own) ← (StandardWorkspace.loadOwn ⟨"main.sol", [⟨"main.sol", source⟩], []⟩).mapError
    reprStr
  let entry := workspace.entry.toModuleId
  let environment := { std.environment with
    modules := std.environment.modules ++ own.modules
    declarations := std.environment.declarations ++ own.declarations
    sourceEntry? := some entry }
  return (std, own, entry, environment)

private def check : Except String Unit := do
  let (std, own, entry, environment) ← setup project
  let whole ← (FullSourceChecking.headers environment entry).mapError reprStr
  let appended ← (FullSourceChecking.appendedHeaders environment entry std.signatures
    own.declarations).mapError reprStr
  unless reprStr appended == reprStr whole do throw "the appended headers differ from the whole's"
  let part ← (FullSourceChecking.checkProject std own entry).mapError reprStr
  unless part.functions.length == 4 && part.methods.length == 3 do
    throw s!"checked {part.functions.length} functions and {part.methods.length} methods"
  let program := part.extend std
  unless program.functions.length == std.functions.length + 4 do throw "the program lost a body"
  -- An overlap with std's implementation is refused as the whole program refuses it.
  let (std, own, entry, environment) ← setup overlapping
  let whole := FullSourceChecking.headers environment entry
  let appended := FullSourceChecking.appendedHeaders environment entry std.signatures
    own.declarations
  match whole, appended with
  | .error (.signatures w), .error (.signatures a) =>
    unless reprStr w == reprStr a do throw s!"overlap: {reprStr a} against {reprStr w}"
    unless w.any (fun | .overlappingImplementation .. => true | _ => false) do
      throw s!"overlap not reported: {reprStr w}"
  | _, _ => throw "overlap: not refused at the signatures"
  -- The hooks.
  let (_, _, _, environment) ← setup project
  let sigs ← (FullSourceChecking.headers environment entry).mapError reprStr
  let f := fun (name : String) => match sigs.functions.find? (·.name == name) with
    | some sig => Except.ok sig
    | none => .error s!"missing {name}"
  let keep ← f "keep"
  let lead ← f "lead"
  let statements := lead.source.value.body.value
  let some letStatement := statements.head? | throw "lead has no statement"
  let leading : SourcePrelude.Leading := fun context state => do
    let block ← @Detail.inferStatementsFuel ⟨true⟩ 64 context statements (Ty.productMany [])
      (state.restoreLexicalScope ⟨[], []⟩)
    return (block.statements, block.state)
  let checked ← (SourcePrelude.checkFunctionBody environment sigs keep (leading? := some leading)
    (guide? := some fun _ state => pure state)).mapError reprStr
  let roots := checked.typedBody.roots
  unless roots.length == 2 do throw s!"{roots.length} roots"
  match roots.head?.bind fun root => checked.typedBody.nodes.find? (·.id == root) with
  | some (.statement first) =>
    unless first.span == letStatement.span do throw "the leading statement is not the first root"
  | _ => throw "the first root is not a statement"
  match SourcePrelude.checkFunctionBody environment sigs keep
      (guide? := some fun _ _ => throw (.unsupportedStatement "guided")) with
  | .error (.unsupportedStatement "guided") => pure ()
  | .ok _ => throw "the guide did not run: accepted"
  | .error e => throw s!"the guide did not run: {reprStr e}"

/-- A small standard library suffices to test which definitions supply ABI clauses. -/
private def codecModule (source : String) : Except String (ProgramEnvironment × ProgramModule) := do
  let std := "pragma solcore; pragma coherence-wrapper ABIDecoder;
    export { ABIEncode, ABIAttribs, ABIDecode, ABIDecoder(*), WordReader, ABITuple(*) };
    trait ABIEncode<a> {} trait ABIAttribs<a> {} trait ABIDecode<a,b> {}
    trait WordReader<a> {} enum ABIDecoder<a,b> { ABIDecoder(b) }
    enum ABITuple<a> { ABITuple(a) }"
  let marker := "pragma solcore; import * from std;
    export { ABIDeriving }; trait ABIDeriving<a> {}"
  let generic := "pragma solcore; export { Generic }; trait Generic<a,r> {}"
  let lib ← (StandardWorkspace.prepareStandard
    [⟨"std.sol", std⟩, ⟨"ABIGeneric.sol", marker⟩, ⟨"Generic.sol", generic⟩]).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", source⟩], []⟩ lib).mapError reprStr
  let env ← (FullSourceChecking.environment loaded).mapError reprStr
  let some m := env.modules.find? (·.id.library == .main) | throw "no main"
  return (env, m)

private def hiddenEncoder : Except String Unit := do
  let (env, m) ← codecModule "pragma solcore; import * from std hiding { ABIEncode };
    import * from std.ABIGeneric; import * from std.Generic; enum E { K(word) }"
  let some src ← (Prepared.DerivedAbi.source? env m).mapError reprStr | throw "no ABI source"
  unless src.encode && (src.scope.imports.traitsNamed "ABIEncode").isEmpty &&
      (src.scope.imports.traitsNamed "$derive.std.ABIEncode").length == 1 do
    throw "hidden encoder or leaked import"

run_cmd if let .error e := hiddenEncoder then throwError "{e}"

private def codecSwitches : Except String Unit := do
  for text in ["import { ABIDeriving as M } from std.ABIGeneric;", "import std.ABIGeneric;"] do
    let (env, m) ← codecModule ("pragma solcore; import { Generic as G } from std.Generic; " ++
      text ++ " trait ABIAttribs<a> {} enum E { K(word) }")
    let some src ← (Prepared.DerivedAbi.source? env m).mapError reprStr | throw "no codec source"
    unless src.encode && (src.scope.imports.standardGeneric? env m.id).isSome &&
        (src.scope.imports.typesNamed "ABIDecoder").isEmpty &&
        (src.scope.imports.typesNamed "$derive.std.ABIDecoder").length == 1 do
      throw "generated references changed user scope"
  let (env, m) ← codecModule "pragma solcore; import * from std.Generic; import * from std;
    trait ABIDeriving<a> {} enum E { K(word) }"
  unless (← (Prepared.DerivedAbi.source? env m).mapError reprStr).isNone do
    throw "a user marker enabled codecs"
  let some e := (env.localTypesNamed m.id "E").head? | throw "missing E"
  unless Prepared.DerivedAbi.missingReason env e.id ==
      some "its defining module must import `ABIDeriving` from std.ABIGeneric" do
    throw "wrong missing marker"

run_cmd if let .error e := codecSwitches then throwError "{e}"

/-- Add a generated row after a written one. Its span is the data declaration's,
and its reader can be more general than the reader in the source. -/
private def generatedOverlap (written generated : String) : Except String Unit := do
  let base := "pragma solcore; import * from std; enum X { K(word) } "
  let (env, m) ← codecModule (base ++ written)
  let (other, _) ← codecModule (base ++ generated)
  let here := fun (d : ProgramDeclaration) => d.id.moduleId == m.id && d.kind == .implementation
  let some item := other.declarations.find? here | throw "missing impl"
  let some original := env.declarations.find? here | throw "missing written"
  let .impl i := original.source.value | throw "expected impl"
  let some data := (env.localTypesNamed m.id "X").head? | throw "missing X"
  let .enum e := data.source.value | throw "expected data"
  let some derived := programDeclarationOfTopItem? m.id m.source.items.length
      { item.source with span := e.span } | throw "missing generated"
  let sigs ← (FullSourceChecking.headers env m.id).mapError reprStr
  let env := { env with declarations := env.declarations ++ [derived] }
  match appendSourceProfileSignatures env sigs [derived] with
  | .error [.overlappingImplementation id prior] =>
    unless id == original.id && prior == derived.id do throw "wrong primary head"
    let some d := SourceChecks.signatureDiagnostic env (.overlappingImplementation id prior)
      | throw "no diagnostic"
    unless d.code == "SC0218" && d.span == SourceChecks.implementationHead i &&
        d.related == some e.value.name.span do throw "wrong overlap location"
  | .error es => throw (reprStr es)
  | .ok _ => throw "accepted overlapping implementations"

run_cmd do
  let encoder := "impl ABIEncode<X> {}"
  if let .error e := generatedOverlap encoder encoder then throwError e

run_cmd do
  let attribs := "impl ABIAttribs<X> {}"
  if let .error e := generatedOverlap attribs attribs then throwError e
  let written := "impl ABIDecode<ABIDecoder<X, word>, X> {}"
  let derived := "impl<r> ABIDecode<ABIDecoder<X, r>, X> where r: WordReader {}"
  if let .error e := generatedOverlap written derived then throwError e

private def genericStandard := "pragma solcore;
 import { Generic as G } from std.Generic;
 export { string, Box, Tri, Empty, fromBox, toTri };
 enum string {}
 enum Box<t> { Box(t, word) }
 enum Tri { A, B(word), C(word, word) }
 enum Empty {}
 function fromBox(b: Box<word>) returns ((word, word)) { return G.from(b); }
 function toTri(r: sum<(), sum<word, (word, word)>>) returns (Tri) { return G.to(r); }"

private def derivedCheck : Except String Unit := do
  let traits := "pragma solcore;
 export { Generic };
 trait Generic<a, rep> { function from(x: a) returns (rep); function to(x: rep) returns (a); }"
  let lib ← (StandardWorkspace.prepareStandard
    [⟨"std.sol", genericStandard⟩, ⟨"Generic.sol", traits⟩]).mapError reprStr
  let (env, root) ← lib.environment
  let checked ← (FullSourceChecking.checkEnvironment env root).mapError reprStr
  let paths := FullSourceChecking.derivedGenericPaths checked.environment checked.signatures
  unless paths.map (·.2) == [["Box", "impl#Generic"], ["Tri", "impl#Generic"]] do
    throw s!"derived: {reprStr (paths.map (·.2))}"
  let methods := checked.methods.filter fun m => paths.any (·.1 == m.id.implementation)
  unless methods.length == 4 do throw s!"{methods.length} derived methods checked"
  unless checked.functions.length == 2 do throw s!"{checked.functions.length} functions checked"

/-- The project's written-declaration checks and the generated-name check. -/
private def writtenChecks : Except String Unit := do
  let codes : List SourceChecks.Diagnostic → List String := fun ds => ds.map (·.code)
  let (std, own, entry, environment) ← setup (project ++ "
 export { keep, keep };")
  match FullSourceChecking.headers environment entry,
      FullSourceChecking.checkProject std own entry with
  | .error (.parameters whole), .error [.parameters part] =>
    unless codes whole == ["SC0124"] && reprStr whole == reprStr part do
      throw s!"export list: {reprStr part} against {reprStr whole}"
  | _, part => throw s!"export list not refused: {reprStr part}"
  -- The contract's generated code reads std.dispatch, which the project imports, without the
  -- function the project declares under the generated name.
  let source := "pragma solcore;
 import * from std;
 import * from std.dispatch hiding { fallback_default_implementation };
 function fallback_default_implementation() {}
 contract C {}"
  let (std, own, entry, _) ← setup source
  match FullSourceChecking.checkProject std own entry with
  | .error errors =>
    unless errors.any (fun | .generatedNames ds => codes ds == ["SC0239"] | _ => false) do
      throw s!"generated names: {reprStr errors}"
    -- The project command's report gives the code and where it points.
    let report := FullSourceChecking.report [⟨"main.sol", source⟩] errors
    unless (report.splitOn "\n").any (·.startsWith "SC0239 main.sol:5:") do
      throw s!"generated names report: {report}"
  | .ok _ => throw "generated names: accepted"

/-- `implementation` after `base` refused as written with an error `refused` holds of, and formed
as a declaration the module derives. -/
private def writtenVersusDerived (base implementation : String)
    (refused : ProgramSignatureError → Bool) : Except String Unit := do
  let (std, own, entry, _) ← setup (base ++ implementation)
  match FullSourceChecking.checkProject std own entry with
  | .error [.signatures errors] =>
    unless errors.any refused do throw s!"written: {reprStr errors}"
  | .error errors => throw s!"written: {reprStr errors}"
  | .ok _ => throw "written: accepted"
  let (_, written) ← (StandardWorkspace.loadOwn
    ⟨"main.sol", [⟨"main.sol", base ++ implementation⟩], []⟩).mapError reprStr
  let some item := (written.declarations.find? fun d => match d.source.value with
      | .impl _ => true
      | _ => false).map (·.source)
    | throw "no implementation"
  let (std, own, entry, environment) ← setup base
  let some module := own.modules.head? | throw "no module"
  let some derived := programDeclarationOfTopItem? module.id module.source.items.length item
    | throw "not a declaration"
  let headers ← (FullSourceChecking.appendedHeaders environment entry std.signatures
    own.declarations).mapError reprStr
  let environment := { environment with declarations := environment.declarations ++ [derived] }
  match appendSourceProfileSignatures environment headers [derived] with
  | .ok signatures =>
    unless signatures.implementations.any (·.id == derived.id) do throw "derived: not formed"
    -- A derived implementation of a trait other than `Generic` is not a `Generic` one.
    unless (FullSourceChecking.derivedGenericPaths environment signatures).isEmpty do
      throw "derived: listed as Generic"
  | .error errors => throw s!"derived: {reprStr errors}"

/-- SC0213 and SC0246 for a written implementation, neither for the same implementation derived. -/
private def derivedConditions : Except String Unit := do
  let pragma := "pragma solcore;
 import * from std;"
  writtenVersusDerived (pragma ++ "
 trait Big<a> { function big(x: a) returns (word); }") "
 impl<t> Big<Box<t>> where Box<t>: Big { function big(x: Box<t>) returns (word) { return 0; } }"
    fun | .pattersonCondition _ => true | _ => false
  writtenVersusDerived pragma "
 impl Ord<Box<word>> { function gt(x: Box<word>, y: Box<word>) returns (word) { return 0; } }"
    fun | .orphanImplementation _ => true | _ => false

/-- A refusal's coded diagnostics and its other errors by stage, sorted; none when accepted. -/
private def outcome {α : Type} : Except (List FullSourceChecking.Error) α → List String
  | .ok _ => []
  | .error errors => (errors.flatMap fun e => match e.diagnostics, e with
      | ds@(_ :: _), _ => ds.map (·.code)
      | [], .prelude _ => ["prelude"] | [], .imports _ => ["imports"]
      | [], .signatures _ => ["signatures"] | [], .formation _ => ["formation"]
      | [], .program _ => ["program"] | [], .derive .. => ["derive"]
      | [], .function .. => ["function"] | [], .method .. => ["method"]
      | [], .contract .. => ["contract"] | [], _ => ["member"]).mergeSort (· ≤ ·)

/-- `source` checked as one program with std and as a project after std checked alone, beside the
project's other files `siblings`: the same outcome both ways, `expected` when it is given. The
project's functions checked each way, by name. -/
private def bothWaysIn (siblings : List Workspace.RawSourceFile) (source : String)
    (expected : Option (List String) := none) : Except String (List String × List String) := do
  let lib ← (StandardWorkspace.prepareStandard standardFiles).mapError reprStr
  let raw : Workspace.RawWorkspace := ⟨"main.sol", ⟨"main.sol", source⟩ :: siblings, []⟩
  let loaded ← (StandardWorkspace.load raw lib).mapError reprStr
  let whole := FullSourceChecking.checkProgram loaded
  let (env, root) ← lib.environment
  let std ← (FullSourceChecking.checkEnvironment env root).mapError reprStr
  let (workspace, own) ← (StandardWorkspace.loadOwn raw).mapError reprStr
  let project := FullSourceChecking.checkProject std own workspace.entry.toModuleId
  unless outcome whole == outcome project do
    throw s!"{source}\n  whole {outcome whole}, project {outcome project}"
  if let some expected := expected then
    unless outcome whole == expected do throw s!"{source}\n  {outcome whole}, not {expected}"
  let names (functions : List SourceInference.CheckedFunction) (signatures : ProgramSignatures) :=
    functions.filterMap fun f => do
      guard (f.declaration.moduleId.library != .standard)
      (signatures.functions.find? (·.id == f.declaration)).map (·.name)
  match whole, project with
  | .ok whole, .ok project =>
    return (names whole.functions whole.signatures, names project.functions project.signatures)
  | _, _ => return ([], [])

private def bothWays (source : String) (expected : Option (List String) := none) :
    Except String Unit := do
  discard <| bothWaysIn [] source expected

/-- The declared identities survive identical printed heads and a filtered publication. -/
private def printedHeads : Except String Unit := do
  let raw : Workspace.RawWorkspace := ⟨"main.sol", [
    ⟨"main.sol", "pragma solcore;
import { T as A } from left;
import { T as B } from right;
trait Val<t> { function val(x: t) returns (word); }
impl Val<A> { function val(x: A) returns (word) { return 1; } }
impl Val<B> { function val(x: B) returns (word) { return 2; } }
function main() returns (word) { return Val.val(B.B()); }"⟩,
    ⟨"left.sol", "pragma solcore; export { T(*) }; enum T { A }"⟩,
    ⟨"right.sol", "pragma solcore; export { T(*) }; enum T { B }"⟩], []⟩
  let loaded ← (loadProgram raw).mapError reprStr
  let sigs ← (buildProgramSignatures loaded.environment).mapError reprStr
  let [first, second] := sigs.implementations | throw "expected two written impls"
  let names ← Prove.Load.NativeNames.publicNames sigs fun _ => true
  let base := "main:main.impl#Val<T>"
  unless names.methods.toList.map Prod.fst == [base ++ ".val", base ++ "#1.val"] do
    throw "the two methods share a public name"
  let one ← Prove.Load.NativeNames.publicNames
    {sigs with implementations := [second, first]} (· == second.id)
  unless one.methods.toList.map Prod.fst == [base ++ "#1.val"] do
    throw "the second impl lost its source ordinal"

run_cmd if let .error e := printedHeads then throwError "{e}"

/-- A function that has a trait's name is published under `.function`, as the loader names it,
also when the function is selected without the trait. -/
private def traitSharedName : Except String Unit := do
  let raw : Workspace.RawWorkspace := ⟨"main.sol", [
    ⟨"main.sol", "pragma solcore;
trait Get<t> { function get(x: t) returns (word); }
impl Get<word> { function get(x: word) returns (word) { return x; } }
function Get(w: word) returns (word) { return w; }
function main() returns (word) { return Get(1); }"⟩], []⟩
  let loaded ← (loadProgram raw).mapError reprStr
  let sigs ← (buildProgramSignatures loaded.environment).mapError reprStr
  let names ← Prove.Load.NativeNames.publicNames sigs fun _ => true
  let shown := names.declarations.toList.map (·.1)
  unless shown == ["main:main.Get", "main:main.impl#Get<word>", "main:main.Get.function",
      "main:main.main"] do
    throw s!"public names {shown}"
  let some f := sigs.functions.find? (·.name == "Get") | throw "no function Get"
  let alone ← Prove.Load.NativeNames.publicNames sigs (· == f.id)
  let shownAlone := alone.declarations.toList.map (·.1)
  unless shownAlone == ["main:main.Get.function"] do
    throw s!"public names of the function alone {shownAlone}"

run_cmd if let .error e := traitSharedName then throwError "{e}"

private def routes : Except String Unit := do
  let pragma := "pragma solcore;\n import * from std;\n "
  bothWays "pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(t) }
    enum Chain { End, Next(Holder<Chain>) }
    function make(x: t) returns (Holder<word>) { return Holder.Hold(x); }
    function main() {}
}" (some [])
  bothWays "pragma solcore;
contract C<t> {
    enum Holder<a> { Hold(a) }
    enum Chain { End, Next(Holder<Chain>) }
    function main() {}
}" (some ["SC0261"])
  bothWays "pragma solcore;
contract C<t> {
    type Id(a) = a;
    type Own = t;
    function keep(x: Id<Own>) returns (t) { return x; }
    function main() {}
}" (some [])
  bothWays "pragma solcore;
contract C<t> {
    type Own = t;
    type Id(a) = a;
    enum Loop { End, Next(Id<Loop>) }
    function main() {}
}" (some ["SC0261"])
  bothWays "pragma solcore;
contract C<t> {
    type Own = t;
    function keep(x: Own<word>) returns (t) { return x; }
    function main() {}
}" (some ["contract"])
  bothWays (pragma ++ "enum Loop { Last, Next(Loop) }") (some ["SC0261"])
  bothWays (pragma ++ "enum Wrap { Wrap(Box<Wrap>) }") (some ["SC0261"])
  bothWays (pragma ++ "contract C { enum E { Last, Next(E) } function main() {} }")
    (some ["SC0261"])
  bothWays (pragma ++ "enum E { E(comptime<word>) }") (some ["SC0258"])
  bothWays (pragma ++ "contract C { enum E { E(comptime<word>) } function main() {} }")
  bothWays "pragma solcore; contract C {}"
  bothWays (pragma ++ "contract C { function f(x: word) public {} }")
  -- A superclass two givens reach takes the first one's proof; a premise two givens solve with
  -- different arguments is ambiguous.
  bothWays "pragma solcore;
 trait Parent<a> { function m(x: a) returns (a); }
 trait Left<a> where a: Parent {}
 trait Right<a> where a: Parent {}
 function want<a>(x: a) returns (a) where a: Parent { return Parent.m(x); }
 function use<a>(x: a) returns (a) where a: Left, a: Right { return Parent.m(want(x)); }" (some [])
  bothWays "pragma solcore; pragma no-bounded-variable-condition; pragma no-patterson-condition;
 trait P<a,b> {} trait Q<a> {} impl<a,b> Q<a> where a: P<b> {}
 function f<a>(x: a) returns (a) where a: Q { return x; }
 function use<a>(x: a) returns (a) where a: P<word>, a: P<bool> { return f(x); }"
    (some ["function"])
  -- A default chosen for an open goal that another default could take over once the type
  -- parameters are instantiated is undecided; one whose rival's condition fails is not.
  let defaults := "pragma solcore; pragma no-patterson-condition;
 enum Wrap<a> { Wrap(a) }
 trait Q<a> {} trait R<a> {} trait S<a> {}
 trait T<a> { function f(x: a) returns (bool); }
 impl<a> R<a> {} impl Q<word> {}
 default impl<a> T<a> where a: R { function f(x: a) returns (bool) { return false; } }"
  let rival := "
 default impl<a> T<Wrap<a>> where a: Q { function f(x: Wrap<a>) returns (bool) { return true; } }"
  bothWays (defaults ++ rival ++ "
 function generic<a>(x: Wrap<a>) returns (bool) { return T.f(x); }") (some ["function"])
  bothWays (defaults ++ rival ++ "
 function closed(x: Wrap<bool>) returns (bool) { return T.f(x); }") (some [])
  bothWays (defaults ++ "
 default impl<a> T<Wrap<a>> where Wrap<a>: S { function f(x: Wrap<a>) returns (bool) { return true; } }
 function generic<a>(x: Wrap<a>) returns (bool) { return T.f(x); }") (some [])

/-- An implementation gives its trait's superclass from its own head and premises. Without
`a: Q`, the superclass `Size<Wrap<a>>` takes std's default, which the program's default for
`Wrap<a>` could take over once `a` is known: refused where it is declared. With it, the program's
default applies, and std's, of a later tier, is no rival. -/
private def superclassDefaults : Except String Unit := do
  let base := "pragma solcore; import * from std;
 enum Wrap<a> { Wrap(a) }
 trait Q<a> {}
 trait B<a> where a: Size { function fb(x: a) returns (word); }
 default impl<a> Size<Wrap<a>> where a: Q {
   function size(x: Wrap<a>) returns (word) { return 2; } }
 "
  bothWays (base ++ "impl<a> B<Wrap<a>> { function fb(x: Wrap<a>) returns (word) { return 10; } }")
    (some ["SC0248"])
  bothWays (base ++
    "impl<a> B<Wrap<a>> where a: Q { function fb(x: Wrap<a>) returns (word) { return 10; } }")
    (some [])
  -- The change of default can also happen inside a superclass proof.
  bothWays ("pragma solcore; pragma no-patterson-condition Inner; import * from std;" ++
    (base.drop "pragma solcore; import * from std;".length).toString ++ "
 trait Inner<a> {}
 impl<a> Inner<a> where a: Size {}
 trait Top<a> where a: Inner {}
 impl<a> Top<Wrap<a>> {}") (some ["SC0248"])
  -- `a: B` and `a: C` both reach `a: A`, which `A<Box<a>>`, the superclass of `B<Box<a>>`, needs.
  bothWays "pragma solcore; import * from std;
 trait A<a> {} trait B<a> where a: A {} trait C<a> where a: A {}
 impl<a> A<Box<a>> where a: A {}
 impl<a> B<Box<a>> where a: B, a: C {}" (some [])

run_cmd if let .error e := check then throwError "{e}"
run_cmd if let .error e := writtenChecks then throwError "{e}"
run_cmd if let .error e := derivedCheck then throwError "{e}"
run_cmd if let .error e := derivedConditions then throwError "{e}"
run_cmd if let .error e := routes then throwError "{e}"
run_cmd if let .error e := superclassDefaults then throwError "{e}"

/-- A project file that the entry does not import is neither checked nor its functions kept. -/
private def unreached : Except String Unit := do
  let main := "pragma solcore;\n import * from std;\n function f() returns (word) { return 1; }"
  let (whole, project) ← bothWaysIn [⟨"spare.sol", "pragma solcore;\n enum Bad { Bad(Bad) }\n \
    function unrelated() returns (word) { return 2; }"⟩] main (some [])
  unless whole == ["f"] && project == ["f"] do throw s!"checked {whole} and {project}, not [f]"
  let (whole, _) ← bothWaysIn [⟨"spare.sol", "pragma solcore;\n enum Bad { Bad(Bad) }"⟩]
    ("pragma solcore;\n import spare;\n function f() returns (word) { return 1; }")
    (some ["SC0261"])
  unless whole.isEmpty do throw s!"an imported recursive type was accepted: {whole}"

run_cmd if let .error e := unreached then throwError "{e}"

/-- Two public methods whose selectors collide: `SC0235` at the second, related to the first. -/
private def collision : Except String Unit := do
  let source := "pragma solcore;\n import * from std;\n import * from std.dispatch;\n \
    contract C {\n function collision_8764(x: word) public {}\n \
    function collision_99992(x: word) public {} }"
  bothWays source
  let (std, own, entry, _) ← setup source
  let second := ((source.splitOn "function collision_99992").headD "").utf8ByteSize
  let first := ((source.splitOn "function collision_8764").headD "").utf8ByteSize
  match FullSourceChecking.checkProject std own entry with
  | .ok _ => throw "a selector collision was accepted"
  | .error errors =>
    unless errors.any (fun
        | .selectors _ [d] => d.code == "SC0235" && d.span.startByte == second &&
            (d.related.map (·.startByte)) == some first
        | _ => false) do
      throw s!"a selector collision had the wrong failure: {reprStr errors}"

run_cmd if let .error e := collision then throwError "{e}"

/-- A written implementation over a function type that requires itself is refused (SC0213), with
any number of parameters and through an alias. -/
private def selfRequiring : Except String Unit := do
  bothWays "pragma solcore;\n trait P<t> {}\n \
    impl P<function() returns (word)> where function() returns (word): P {}" (some ["signatures"])
  bothWays "pragma solcore;\n trait P<t> {}\n \
    impl<t> P<function(t, t) returns (t)> where function(t, t) returns (t): P {}"
    (some ["signatures"])
  bothWays "pragma solcore;\n type F = function(word, word) returns (word);\n trait P<t> {}\n \
    impl P<F> where F: P {}" (some ["signatures"])

run_cmd if let .error e := selfRequiring then throwError "{e}"

/-- A function type renamed where it is imported keeps its two parameters: a function of one pair
does not take its place, and a value of it is called with two arguments. -/
private def renamedCallable : Except String Unit := do
  let lib : Workspace.RawSourceFile := ⟨"lib.sol", "pragma solcore;\n export { Binary, Unary };\n \
    type Binary = function(word, word) returns (word);\n \
    type Unary = function((word, word)) returns (word);"⟩
  let header := "pragma solcore;\n import * from std;\n import { Binary as OpB } from lib;\n "
  discard <| bothWaysIn [lib] (header ++ "function f() returns (OpB) { \
    return lam (p: (word, word)) -> word { return 0; }; }") (some ["function"])
  discard <| bothWaysIn [lib] (header ++ "function single(p: (word, word)) returns (word) \
    { return 0; }\n function f() returns (OpB) { return single; }") (some ["function"])
  discard <| bothWaysIn [lib] (header ++ "function f(g: OpB, x: word) returns (word) \
    { return g(x, x); }") (some [])

run_cmd if let .error e := renamedCallable then throwError "{e}"

end Solcore.Test.SourceProjectChecks
