import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

/-!
# Written-source rules on the compiler's fixtures

Each test checks one of solcore-rs's `crates/uitest` fixtures through
`FullSourceChecking.checkProgram` and compares each coded diagnostic, as `code file:line:column`,
with the fixture's snapshot. The fixture's modules are as written; a fixture that imports std
gets a small std with the declarations it uses.
-/

open Solcore Solcore.Frontend

namespace Solcore.Test.SourceRules

/-- The 1-based line and column of a byte offset. -/
private def position (source : String) (byte : Nat) : Nat × Nat := Id.run do
  let bytes := source.toUTF8
  let mut line := 1
  let mut column := 1
  for i in [0:byte] do
    if bytes[i]! == 10 then
      line := line + 1
      column := 1
    else column := column + 1
  return (line, column)

private def diagnosticsOf : FullSourceChecking.Error → List SourceChecks.Diagnostic
  | .parameters ds => ds
  | .function _ _ (.beforeInference ds) | .function _ _ (.afterInference ds) => ds
  | .method _ _ (.beforeInference ds) | .method _ _ (.afterInference ds) => ds
  | _ => []

private def uncoded : FullSourceChecking.Error → Bool
  | .parameters _ => false
  | .function _ _ (.beforeInference _) | .function _ _ (.afterInference _) => false
  | .method _ _ (.beforeInference _) | .method _ _ (.afterInference _) => false
  | _ => true

/-- The program's coded diagnostics as `code file:line:column`, sorted, and its errors without a
code. -/
private def check (standard : String) (sources : List (String × String)) :
    Except String (List String × List FullSourceChecking.Error) := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩]).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  match FullSourceChecking.checkProgram loaded with
  | .ok _ => return ([], [])
  | .error errors =>
    let found := errors.flatMap diagnosticsOf |>.map fun d =>
      let text := ((sources.find? (·.1 == d.span.source.path)).map (·.2)).getD ""
      let (line, column) := position text d.span.startByte
      s!"{d.code} {d.span.source.path}:{line}:{column}"
    return (found.mergeSort (· ≤ ·), errors.filter uncoded)

/-- The fixture's snapshot codes are found, and nothing else refuses it. -/
private def expect (name : String) (standard : String) (sources : List (String × String))
    (expected : List String) : Except String Unit := do
  let (found, others) ← check standard sources
  unless others.isEmpty do throw s!"{name}: refused without a code: {reprStr others}"
  unless found == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {found}"

private def noStd := "pragma solcore;"

/-- `typeck/repeated_type_parameters`. -/
private def repeatedTypeParameters := "pragma solcore;

function free<T, T>() {}
type Alias(T, T) = T;
struct S<T, T> {
    value: T;
}
enum E<T, T> {
    Some(T)
}
contract C<T, T> {
    function method<U, U>() {}
    function main() {}
}
trait Repeated<T, T> {}
trait P<T> {
    function method<U, U>(x: T);
}
impl<T, T> P<T> {
    function method<V, V>(x: T) {}
}
"

/-- Rule: a name repeated in a type parameter list (`SC0124`). -/
private def typeParameterLists : Except String Unit :=
  expect "repeated_type_parameters" noStd [("main.sol", repeatedTypeParameters)]
    ["SC0124 main.sol:3:18", "SC0124 main.sol:4:15", "SC0124 main.sol:5:13",
     "SC0124 main.sol:8:11", "SC0124 main.sol:11:15", "SC0124 main.sol:12:24",
     "SC0124 main.sol:15:19", "SC0124 main.sol:17:24", "SC0124 main.sol:19:9",
     "SC0124 main.sol:20:24"]

run_cmd if let .error e := typeParameterLists then throwError "{e}"

/-- `typeck/repeated_members`. -/
private def repeatedMembers := "pragma solcore;

contract C {
    x: word;
    x: word;
    x: bool;
    function main() {}
}
trait Repeated<T> {
    function f(x: T);
    function f(x: word);
}
trait P<T> {
    function use(x: T);
}
impl P<word> {
    function use(x: word) {}
    function use(x: word) {}
}
"

/-- `typeck/shorthand_constructor_ambiguous`. -/
private def shorthandConstructorAmbiguous := "pragma solcore;

enum Choice {
    Same(word),
    Same(bool)
}

function ambiguous() returns (Choice) {
    return .Same(1);
}
"

/-- Rule: a repeated member of a contract, trait, impl or enum (`SC0108`). The snapshot of
`shorthand_constructor_ambiguous` also has `SC0224` at 9:12, at the ambiguous `.Same(1)`, which
is not reached: the check stops at the declarations. -/
private def repeatedMemberNames : Except String Unit := do
  expect "repeated_members" noStd [("main.sol", repeatedMembers)]
    ["SC0108 main.sol:5:5", "SC0108 main.sol:6:5", "SC0108 main.sol:11:14",
     "SC0108 main.sol:18:14"]
  expect "shorthand_constructor_ambiguous" noStd [("main.sol", shorthandConstructorAmbiguous)]
    ["SC0108 main.sol:5:5"]

run_cmd if let .error e := repeatedMemberNames then throwError "{e}"

/-- `typeck/unused_impl_parameter`. -/
private def unusedImplParameter := "pragma solcore;

trait Plain<T> {}
impl<A, B> Plain<A> {}

pragma no-bounded-variable-condition Relaxed;
trait Relaxed<T> {
    function go(x: T);
}
impl<A, B> Relaxed<A> {
    function go(x: A) {
        let methodOnly: B;
    }
}
"

/-- Rule: an impl's type parameter that neither its head nor its `where` clause spells
(`SC0126`); a use in a method body does not count. -/
private def unusedImplParameters : Except String Unit := do
  expect "unused_impl_parameter" noStd [("main.sol", unusedImplParameter)]
    ["SC0126 main.sol:4:9", "SC0126 main.sol:10:9"]

run_cmd if let .error e := unusedImplParameters then throwError "{e}"

end Solcore.Test.SourceRules
