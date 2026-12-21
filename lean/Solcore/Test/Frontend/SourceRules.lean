import Solcore.Frontend.FullSourceChecking
import Solcore.Frontend.StandardWorkspace
import Lean.Elab.Command

/-!
# Written-source rules on the Rust compiler's fixtures

Each test checks a fixture from `crates/uitest` through `FullSourceChecking.checkProgram` and
compares each coded diagnostic, as `code file:line:column`, with the fixture's snapshot. The
fixture's modules are as written; a fixture that imports std gets a small std with the declarations
it uses.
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

/-- A diagnostic as `code file:line:column`. -/
private def located (sources : List (String × String)) (d : SourceChecks.Diagnostic) : String :=
  let text := ((sources.find? (·.1 == d.span.source.path)).map (·.2)).getD ""
  let (line, column) := position text d.span.startByte
  s!"{d.code} {d.span.source.path}:{line}:{column}"

/-- `SourceChecks.addedDeclarations` over the entry library's modules and declarations, the
project route's checks, gives what `SourceChecks.declarations` gives on the whole program, whose
std passes them. -/
private def addedAgrees (name : String) (environment : ProgramEnvironment) : Except String Unit := do
  let modules := environment.modules.filter (·.id.library == .main)
  let declarations := environment.declarations.filter (·.id.moduleId.library == .main)
  let shown := fun (ds : List SourceChecks.Diagnostic) =>
    (ds.map fun d => s!"{d.code} {d.span.source.path}:{d.span.startByte}:{d.message}").mergeSort
      (· ≤ ·)
  let whole := shown (SourceChecks.declarations environment)
  let added := shown (SourceChecks.addedDeclarations environment modules declarations)
  unless whole == added do throw s!"{name}: the added part's checks give {added}, the whole's {whole}"

/-- The program loaded with the given std, its entry `main.sol`. -/
private def load (standard : String) (sources : List (String × String)) :
    Except String LoadedProgram := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", standard⟩]).mapError reprStr
  (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr

/-- The program's coded diagnostics as `code file:line:column`, sorted, and its errors without a
code. -/
private def check (standard : String) (sources : List (String × String)) :
    Except String (List String × List FullSourceChecking.Error) := do
  match FullSourceChecking.checkProgram (← load standard sources) with
  | .ok _ => return ([], [])
  | .error errors =>
    let found := errors.flatMap diagnosticsOf |>.map (located sources)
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

/-- `typeck/comptime_assignment`: every binding it assigns is written `comptime`, at `comptime<T>`
or at an alias of one, so each assignment is found before inference. -/
private def comptimeAssignment := "pragma solcore;

// An assignment whose root is a binding of `comptime` type is refused at
// checking (SC0257), once, at the assignment: a `let` annotated `comptime<T>`
// (also through an alias) or a `comptime` parameter, in every spelling.
import * from std;

type Static = comptime<word>;
struct P {
    x: word;
    y: word;
}
struct Q {
    inner: P;
    z: word;
}
type StaticP = comptime<P>;

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function lets(input: word) returns (word) {
    let p: comptime<word> = 1;
    p = 3;
    let a: Static = 1;
    a = 3;
    p += 3;
    p -= 1;
    p *= 2;
    p ~=;
    assembly {
        p := 3
        if 1 {
            a := 4
        }
    }
    if (input == 5) {
        p = 4;
    }
    if (false) {
        p = input;
    }
    return takeStatic(p) + takeStatic(a);
}

function fields() returns (word) {
    let s: comptime<P> = P(1, 2);
    s.x = 3;
    let t: StaticP = P(1, 2);
    t.y += 3;
    let q: comptime<Q> = Q(P(1, 2), 3);
    q.inner.x = 5;
    q.inner.y ~=;
    return takeStatic(s.x) + takeStatic(t.y) + takeStatic(q.inner.x);
}

function params(comptime p: word, a: Static, comptime s: P) returns (word) {
    p = 3;
    a += 1;
    s.x = 4;
    assembly {
        p := 5
    }
    return takeStatic(p) + takeStatic(a) + takeStatic(s.x);
}

function lambdas() returns (word) {
    let p: comptime<word> = 1;
    let f: function () returns (word) = lam () -> word {
        p = 3;
        return 0;
    };
    let g: function (word) returns (word) = lam (comptime x: word) -> word {
        x = 3;
        return x;
    };
    let h: function (word) returns (word) = lam (x: Static) -> word {
        x = 4;
        return x;
    };
    return takeStatic(p) + f() + g(1) + h(1);
}

function lambdaFields() returns (word) {
    let s: comptime<P> = P(1, 2);
    let f: function () returns (word) = lam () -> word {
        s.x = 3;
        return 0;
    };
    let g: function (P) returns (word) = lam (comptime t: P) -> word {
        t.y = 3;
        return 0;
    };
    let h: function (P) returns (word) = lam (t: StaticP) -> word {
        t.y += 3;
        return 0;
    };
    return f() + g(P(1, 2)) + h(P(1, 2));
}

function staticResult() returns (comptime<word>) {
    let p: comptime<word> = 1;
    p = 3;
    return p;
}
"

/-- Bindings of a type known only while compiling: an `integer` parameter, `let` and lambda
parameter. `accepted` writes a runtime copy of a `comptime` value, a runtime pattern's name, a
lambda parameter that shadows a `comptime` local, and a copy of a runtime local. The positions match
those reported by the Rust compiler. -/
private def comptimeOnly := "pragma solcore;

enum Pair {
    Pair(word, word)
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function integers(n: integer) returns (word) {
    n = 2;
    let i: integer = 3;
    i = 4;
    let g: function (integer) returns (word) = lam (k: integer) -> word {
        k = 5;
        return 0;
    };
    return 0;
}

function accepted(input: word) returns (word) {
    let p: comptime<word> = 1;
    let r: word = p;
    r = input;
    let runtime: Pair = Pair(input, 2);
    match (runtime) {
        case (Pair(n, m)) {
            n = 3;
        }
    }
    let f: function (word) returns (word) = lam (p: word) -> word {
        p = 2;
        return p;
    };
    let w: word = input;
    let copy = w;
    copy = 2;
    let t: word = takeStatic(p);
    return r;
}
"

/-- Rule: an assignment rooted, through fields, at a binding of `comptime` type (`SC0257`). -/
private def comptimeAssignments : Except String Unit := do
  expect "comptime_assignment" noStd [("main.sol", comptimeAssignment)]
    ["SC0257 main.sol:25:5", "SC0257 main.sol:27:5", "SC0257 main.sol:28:5",
     "SC0257 main.sol:29:5", "SC0257 main.sol:30:5", "SC0257 main.sol:31:5",
     "SC0257 main.sol:33:9", "SC0257 main.sol:35:13", "SC0257 main.sol:39:9",
     "SC0257 main.sol:42:9", "SC0257 main.sol:49:5", "SC0257 main.sol:51:5",
     "SC0257 main.sol:53:5", "SC0257 main.sol:54:5", "SC0257 main.sol:59:5",
     "SC0257 main.sol:60:5", "SC0257 main.sol:61:5", "SC0257 main.sol:63:9",
     "SC0257 main.sol:71:9", "SC0257 main.sol:75:9", "SC0257 main.sol:79:9",
     "SC0257 main.sol:88:9", "SC0257 main.sol:92:9", "SC0257 main.sol:96:9",
     "SC0257 main.sol:104:5"]
  expect "comptime_only" noStd [("main.sol", comptimeOnly)]
    ["SC0257 main.sol:12:5", "SC0257 main.sol:14:5", "SC0257 main.sol:16:9"]

run_cmd if let .error e := comptimeAssignments then throwError "{e}"

/-- The declarations of std that `typeck/comptime_constructor_and_result_args` uses. -/
private def addAndMul := "pragma solcore;
export { Add, Mul };
trait Add<t> {
    function add(l: t, r: t) returns (t);
}
trait Mul<t> {
    function mul(l: t, r: t) returns (t);
}
impl Add<word> {
    function add(l: word, r: word) returns (word) {
        return l;
    }
}
impl Mul<word> {
    function mul(l: word, r: word) returns (word) {
        return l;
    }
}
"

/-- `typeck/comptime_constructor_and_result_args`. -/
private def comptimeConstructorAndResultArgs := "pragma solcore;

// A data constructor's value is known exactly when all its arguments are: a
// constructor with a runtime argument at a compile-time position is refused at
// checking (SC0241, SC0240). Every argument of a function with a `comptime`
// result is read while compiling: a runtime argument is refused at the call
// (SC0240), also when the parameter is not declared `comptime`.
import * from std;

struct P {
    x: word;
    y: word;
}
enum E {
    A,
    B
}
enum Box<a> {
    Box(a)
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}
function takeP(comptime p: P) returns (word) {
    return p.x;
}
function twice(comptime n: word, v: word) returns (comptime<word>) {
    return n * 2;
}
function plus(n: word, v: word) returns (comptime<word>) {
    return n + v;
}
function code(e: E) returns (word) {
    match (e) {
        case (E.A) {
            return 1;
        }
        case (E.B) {
            return 2;
        }
    }
}

// Refused: a runtime argument.
function refused(input: word) returns (word) {
    let p: comptime<P> = P(input, 2);
    let q = takeP(P(1, input));
    let r = twice(2, input);
    let s: comptime<word> = plus(input, 1);
    return p.x + q + r + s + takeStatic(plus(1, input));
}

// Refused: a runtime field of an aggregate that also holds a lambda (the
// specialize audit fixtures `runtime_fields_in_callable_aggregates_*`).
function aggregateParam(input: word) returns (word) {
    let boxed = Box((lam () -> word {
                return input;
            }, input));
    match (boxed) {
        case (Box((invoke, payload))) {
            return takeStatic(payload);
        }
    }
}
function aggregateLet(input: word) returns (word) {
    let boxed = Box((lam () -> word {
                return input;
            }, input));
    match (boxed) {
        case (Box((invoke, payload))) {
            let copy: comptime<word> = payload;
            return copy;
        }
    }
}

// Accepted: every argument known.
function accepted(input: word) returns (word) {
    let k: comptime<word> = 4;
    let p: comptime<P> = P(1, 2);
    let q = takeP(P(k, 3));
    let e: comptime<E> = E.B;
    let r = twice(2, 3) + plus(k, 1);
    return p.x + q + r + takeStatic(plus(1, 2)) + code(e) + input;
}
"

/-- Parameters of a type known only while compiling, as std's `impl Eq<integer>` has them: they
are known while compiling, so they may be passed to an integer primitive. -/
private def integerParameters := "pragma solcore;

function isZero(x: integer) returns (bool) {
    return integerEq(x, 0);
}
"

/-- Rule: a run-time value where the compiler must know one: a `comptime let`'s initializer
(`SC0241`), an argument at a `comptime` parameter or of a function whose result is `comptime`
(`SC0240`). A constructor's value is known when its arguments are. -/
private def comptimeValues : Except String Unit := do
  expect "comptime_constructor_and_result_args" addAndMul
    [("main.sol", comptimeConstructorAndResultArgs)]
    ["SC0241 main.sol:47:26", "SC0240 main.sol:48:19", "SC0240 main.sol:49:22",
      "SC0240 main.sol:50:34", "SC0240 main.sol:51:49", "SC0240 main.sol:62:31",
      "SC0241 main.sol:72:40"]
  expect "integer_parameters" noStd [("main.sol", integerParameters)] []

run_cmd if let .error e := comptimeValues then throwError "{e}"

/-- `typeck/comptime_field`. -/
private def comptimeField := "pragma solcore;

// A field whose declared type is `comptime<T>` at its top, also through an
// alias, is refused at its declaration (SC0258): a value is known while
// compiling as a whole, and every field of a `comptime<S>` value is already
// comptime. `comptime<T>` inside a type argument is not a field's stage.
import * from std;

type Static = comptime<word>;

struct S {
    a: comptime<word>;
    b: word;
    c: Static;
}

enum E {
    One(comptime<word>),
    Two(word, comptime<(word, word)>)
}

enum Nest<a> {
    Leaf(a)
}

// Accepted: `comptime` inside a type argument.
enum Holder<a> {
    Next(Nest<comptime<a>>)
}

struct Plain {
    x: word;
    y: word;
}

function takeStatic(comptime s: word) returns (word) {
    return s;
}

// Accepted: a field of a `comptime` value is comptime.
function fieldOfStaticValue() returns (word) {
    let p: comptime<Plain> = Plain(1, 2);
    return takeStatic(p.x);
}
"

/-- `nameres/duplicate_export_list`'s and `nameres/duplicate_export_wildcard`'s `main.sol`. -/
private def importsF := "pragma solcore;

import { f } from lib;

function main() returns (word) {
    return f();
}
"

/-- `nameres/duplicate_export_list`'s `lib.sol`. -/
private def duplicateExportList := "pragma solcore;

import util;

enum E {
    A,
    B
}

function f() returns (word) {
    return 1;
}

function g() returns (word) {
    return 2;
}

export { f, g, f, E(A, B, A) };
export { E(A), E(B) };
export util.{ h, h };
export util.{ D(X, X) };
"

/-- `nameres/duplicate_export_list`'s `util.sol`. -/
private def duplicateExportListUtil := "pragma solcore;

enum D {
    X,
    Y
}

function h() returns (word) {
    return 3;
}

export { h, D(*) };
"

/-- `nameres/duplicate_export_wildcard`'s `lib.sol`. -/
private def duplicateExportWildcard := "pragma solcore;

import util;

function f() returns (word) {
    return 1;
}

export { *, * };
export { util.*, util.* };
export util.{ *, * };
"

/-- `nameres/duplicate_export_wildcard`'s `util.sol`. -/
private def duplicateExportWildcardUtil := "pragma solcore;

function h() returns (word) {
    return 3;
}

export { h };
"

/-- The coded diagnostics of `SourceChecks.declarations` on the loaded program together with
`checkProgram`'s, each once, are the snapshot's, and nothing refuses it without a code. -/
private def expectDeclarations (name : String) (standard : String)
    (sources : List (String × String)) (expected : List String) : Except String Unit := do
  let environment := (← load standard sources).environment
  addedAgrees name environment
  let declared := (SourceChecks.declarations environment).map (located sources)
  let (found, others) ← check standard sources
  unless others.isEmpty do throw s!"{name}: refused without a code: {reprStr others}"
  let all := (declared ++ found).foldl (fun seen d => if seen.contains d then seen else seen ++ [d]) []
  unless all.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {all}"

private def aliasFields : Except String Unit := do
  expectDeclarations "field aliases" noStd [("main.sol", "pragma solcore;

type Pair(a) = (a, a);

// A field whose aliases do not expand is an error, never a field that stores
// nothing: here one misses an alias argument, and one exhausts the expansion
// budget before the field that holds `Wide` itself.
enum Short {
    Short(Pair)
}

enum Wide {
    End,
    Next(Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<word>>>>>>>>>>>>>, Wide)
}")]
    ["SC0216 main.sol:3:6", "SC0243 main.sol:3:6"]
  expectDeclarations "preceding alias" noStd [("main.sol", "pragma solcore;
type Id(a) = a;
type Pair(a) = (a, a);
enum Wide { K((Id<word>, Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<word>>>>>>>>>>>>>)) }")] ["SC0243 main.sol:3:6"]
  expectDeclarations "cyclic field" noStd [("main.sol", "pragma solcore;
type Own = Own;
enum Cell { Hold(Own) }")] ["SC0215 main.sol:2:6"]
  expectDeclarations "independent fields" noStd [("main.sol", "pragma solcore;
type Id(a) = a;
enum Loop { More(Id, Loop) }")] ["SC0216 main.sol:2:6", "SC0261 main.sol:3:22"]
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", "pragma solcore;
type Pair(a) = (a,a);
enum E { E(Pair) }"⟩]).mapError reprStr
  let (env, root) ← lib.environment
  match FullSourceChecking.checkEnvironment env root with
  | .error [.parameters [d]] => unless d.code == "SC0216" do throw (reprStr d)
  | _ => throw "missing std alias diagnostic"

run_cmd if let .error e := aliasFields then throwError "{e}"

/-- A contract's own data types with fields of `comptime` type. Positions match those reported by
the Rust compiler. -/
private def contractComptimeField := "pragma solcore;

// A contract's own data types and aliases are checked as the module's are: a
// field of `comptime` type at its top is refused (SC0258).
contract C {
    type Static = comptime<word>;
    enum E {
        E(comptime<word>)
    }
    struct S {
        a: Static;
        b: word;
    }
    enum Nest<a> {
        Leaf(a)
    }
    enum Holder<a> {
        Next(Nest<comptime<a>>)
    }
    function main() {}
}
"

/-- Rule: a field of `comptime` type at its top, also through an alias, a module's or a
contract's own (`SC0258`), and a name, a wildcard or a constructor written twice in one export
list (`SC0124`). -/
private def declarationRules : Except String Unit := do
  expectDeclarations "comptime_field" noStd [("main.sol", comptimeField)]
    ["SC0258 main.sol:12:8", "SC0258 main.sol:14:8", "SC0258 main.sol:18:9",
      "SC0258 main.sol:19:15"]
  expectDeclarations "contract_comptime_field" noStd [("main.sol", contractComptimeField)]
    ["SC0258 main.sol:8:11", "SC0258 main.sol:11:12"]
  expectDeclarations "duplicate_export_list" noStd
    [("main.sol", importsF), ("lib.sol", duplicateExportList), ("util.sol", duplicateExportListUtil)]
    ["SC0124 lib.sol:18:16", "SC0124 lib.sol:18:27", "SC0124 lib.sol:19:16",
      "SC0124 lib.sol:20:18", "SC0124 lib.sol:21:20"]
  expectDeclarations "duplicate_export_wildcard" noStd
    [("main.sol", importsF), ("lib.sol", duplicateExportWildcard),
      ("util.sol", duplicateExportWildcardUtil)]
    ["SC0124 lib.sol:9:13", "SC0124 lib.sol:10:18", "SC0124 lib.sol:11:18"]

run_cmd if let .error e := declarationRules then throwError "{e}"

/-- `typeck/dispatch_name_collision_full`, `std.dispatch`'s import left out: the check reads the
module as written. -/
private def dispatchNameCollision := "pragma solcore;

import * from std;
// std.dispatch is left out: the check reads the module as written.

enum DispatchNameTy_C_ping {
    Collision
}

contract C {
    function ping() public returns (uint256) {
        return uint256(0);
    }
}
"

/-- A collision with each kind of declaration and two names no contract generates. The Rust
compiler reports all six collisions (`SC0229`) at the positions in `dispatchNameRules`. It also
reports `SC0105` at the trait and `SC0101` and `SC0103` at `C`. -/
private def dispatchNameKinds := "pragma solcore;
import * from std;
// std.dispatch is left out: the check reads the module as written.
// Each declaration named as a dispatch name type that a contract of this
// module generates is refused at its name (SC0229).
type DispatchNameTy_C_alias = word;
trait DispatchNameTy_C_tr<a> {}
contract DispatchNameTy_C_own {}
contract C {
    enum DispatchNameTy_C_local {
        L
    }
    type DispatchNameTy_C_inner = word;
    function alias() public {}
    function tr() public {}
    function own() public {}
    function local() public {}
    function inner() public {}
    function hidden() {}
}
// Not generated: a function that is not public, and a contract with `main`.
enum DispatchNameTy_C_hidden {
    H
}
enum DispatchNameTy_M_f {
    F
}
contract M {
    function main() {}
}
// A name with an underscore ends with the two names' lengths.
enum DispatchNameTy_U_V_do_it__3_5 {
    U
}
contract U_V {
    function do_it() public {}
}
"

/-- The `SC0229` diagnostics of `SourceChecks.declarations` on the loaded program are the
snapshot's. Without std the generated code's names are undefined, which the same checks report
(`undefinedGeneratedNames`). -/
private def expectDispatchCollisions (name : String) (sources : List (String × String))
    (expected : List String) : Except String Unit := do
  let found := ((SourceChecks.declarations (← load noStd sources).environment).filter
    (·.code == "SC0229")).map (located sources)
  unless found.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {found}"

/-- Rule: a declaration named as a dispatch name type a contract of its module generates
(`SC0229`). -/
private def dispatchNameRules : Except String Unit := do
  expectDispatchCollisions "dispatch_name_collision_full" [("main.sol", dispatchNameCollision)]
    ["SC0229 main.sol:6:6"]
  expectDispatchCollisions "dispatch_name_kinds" [("main.sol", dispatchNameKinds)]
    ["SC0229 main.sol:6:6", "SC0229 main.sol:7:7", "SC0229 main.sol:8:10",
      "SC0229 main.sol:10:10", "SC0229 main.sol:13:10", "SC0229 main.sol:32:6"]

run_cmd if let .error e := dispatchNameRules then throwError "{e}"

/-- A data type with a `Generic` implementation by hand in its module, one with it in a module of
an import cycle, and one the module's pragma excludes, without std: the module declares
`Generic`. -/
private def manualGeneric := "pragma solcore;

import * from swapped;

export { S(*), Generic };

trait Generic<a, rep> {
    function from(x: a) returns (rep);
    function to(x: rep) returns (a);
}

// `swapped` implements `Generic` for `S` by hand; `E` is implemented here; `F` is excluded.
struct S {
    a: word;
}

enum E {
    A(word)
}

impl Generic<E, word> {
    function from(x: E) returns (word) {
        match (x) {
            case E.A(a) { return a; }
        }
    }
    function to(r: word) returns (E) {
        return E.A(r);
    }
}

pragma no-generic-instance-for F;

enum F {
    F(word)
}

impl Generic<F, word> {
    function from(x: F) returns (word) {
        match (x) {
            case F.F(a) { return a; }
        }
    }
    function to(r: word) returns (F) {
        return F.F(r);
    }
}
"

private def manualGenericSwapped := "pragma solcore;

import { S, Generic } from main;

impl Generic<S, word> {
    function from(x: S) returns (word) {
        match (x) {
            case S(a) { return a; }
        }
    }
    function to(r: word) returns (S) {
        return S(r);
    }
}
"

/-- A user trait named `Generic` has no compiler-derived implementations. -/
private def manualGenericRules : Except String Unit := do
  let user ← load noStd [("main.sol", manualGeneric), ("swapped.sol", manualGenericSwapped)]
  addedAgrees "manual_generic" user.environment
  unless (SourceChecks.declarations user.environment).isEmpty do throw "user Generic derived"
  expect "own_generic" noStd [("main.sol", "pragma solcore;
trait Generic<t, r> { function from(x: t) returns (r); function to(x: r) returns (t); }
enum E { E(word) }
impl Generic<E, word> {
    function from(x: E) returns (word) { return 1; }
    function to(x: word) returns (E) { return E(x); }
}")] []
  let standard ← (StandardWorkspace.prepareStandard
    [⟨"std.sol", noStd⟩, ⟨"Generic.sol", "pragma solcore;
export { Generic };
trait Generic<a, rep> { function from(x: a) returns (rep); function to(x: rep) returns (a); }"⟩]).mapError reprStr
  let source := "pragma solcore;
import { Generic as G } from std.Generic;
enum E { A(word) }
impl G<E, word> {
    function from(x: E) returns (word) { return 1; }
    function to(r: word) returns (E) { return E.A(r); }
}"
  let loaded ← (StandardWorkspace.load ⟨"main.sol", [⟨"main.sol", source⟩], []⟩ standard).mapError reprStr
  addedAgrees "renamed_generic" loaded.environment
  let found := (SourceChecks.declarations loaded.environment).map (located [("main.sol", source)])
  unless found == ["SC0227 main.sol:3:6"] do throw s!"renamed Generic errors: {found}"

run_cmd if let .error e := manualGenericRules then throwError "{e}"

/-- A std with the modules and declarations the generated code names: std's root, `std.dispatch`,
and the two modules the marker fixture imports. -/
private def generatedStandard : List (String × String) :=
  [("std.sol", "pragma solcore;

export { uint256(*), calldata(*), ABITuple(*), Proxy(*), memory(*), DynArray(*), bytes,
    MemoryWordReader, abi_decode, string };

enum uint256 {
    uint256(word)
}

enum calldata<t> {
    calldata(word)
}

enum ABITuple<t> {
    ABITuple(t)
}

enum Proxy<t> {
    Proxy
}

enum memory<t> {
    memory(word)
}

enum DynArray<t> {
    DynArray(word)
}

enum bytes {}

enum string {}

enum MemoryWordReader {}

function abi_decode(s: memory<bytes>, p: Proxy<word>, r: Proxy<MemoryWordReader>) returns (word) {
    return 0;
}
"),
    ("dispatch.sol", "pragma solcore;

import * from std;

export { Contract(*), Method(*), Fallback(*), SigString, TupleValue(*), MethodFields,
    MethodElement, Payable, NonPayable, RunContract, fallback_default_implementation };

enum Contract<methods, fb> {
    Contract(methods, fb)
}

enum Method<name, payability, args, rets, fn> {
    Method(Proxy<name>, Proxy<payability>, Proxy<args>, Proxy<rets>, fn)
}

enum Fallback<payability, args, rets, fn> {
    Fallback(Proxy<payability>, Proxy<args>, Proxy<rets>, fn)
}

trait SigString<t> {
    function sigStr(x: Proxy<t>) returns (string);
}

enum TupleValue<t> {
    TupleValue(t)
}

trait MethodFields<t> {}

trait MethodElement<t> {}

enum Payable {}

enum NonPayable {}

trait RunContract<c> {
    function exec(v: c) returns (());
}

function fallback_default_implementation() returns (()) {
    return ();
}
"),
    ("Generic.sol", "pragma solcore;

export { Generic };

enum Generic {}
"),
    ("ABIGeneric.sol", "pragma solcore;

export { ABIGeneric };

enum ABIGeneric {}
")]

/-- `typeck/contract_generated_marker_replacement`. -/
private def generatedMarker := "pragma solcore;
import * from std;
import * from std.dispatch hiding { TupleValue };
import * from std.Generic;
import * from std.ABIGeneric;

enum TupleValue<t> {
    TupleValue(t)
}

contract Pair {
    function f(x: (uint256, uint256)) public {}
}
"

/-- `typeck/contract_generated_dispatch_replacement`. -/
private def generatedDispatch := "pragma solcore;
import * from std;
import * from std.dispatch hiding { fallback_default_implementation };

function fallback_default_implementation() {}

contract C {
    function f() public {}
}
"

/-- `typeck/contract_generated_spelling_replacements`. -/
private def generatedSpelling := "pragma solcore;
import * from std;
import * from std.dispatch hiding { MethodFields, MethodElement };

trait MethodFields<t> {}
trait MethodElement<t> {}

contract C {
    function scalar(x: uint256) public {}
    function arrayInput(x: calldata<array<uint256>>) public {}
}
"

/-- `typeck/contract_generated_decoder_replacements`. -/
private def generatedDecoder := "pragma solcore;
enum Proxy<t> {
    Proxy
}
enum memory<t> {
    memory(word)
}
enum bytes {}
enum MemoryWordReader {}
function abi_decode(s: memory<bytes>, p: Proxy<word>, r: Proxy<MemoryWordReader>) returns (word) {
    return 9;
}
contract C {
    constructor(x: word) {}
    function main() {}
}
"

/-- `typeck/contract_generated_constructor_replacement`. The snapshot also has `SC0207` at the
constructor, from checking the generated decoder; this test reads `SC0239` alone. -/
private def generatedConstructor := "pragma solcore;
import * from std hiding { ABITuple };
import * from std.dispatch;

enum ABITuple<t> {
    ABITuple(t)
}

contract C {
    constructor(x: (uint256, bool)) {}
    function main() {}
}
"

/-- A contract whose generated code finds std's definitions: a constructor with a tuple, a public
function with a tuple, and a payable one with an array. -/
private def generatedCanonical := "pragma solcore;
import * from std;
import * from std.dispatch;

contract C {
    constructor(x: (uint256, uint256)) {}
    function f(x: (uint256, uint256)) public returns ((uint256, uint256)) {
        return x;
    }
    function g(x: calldata<array<uint256>>) public payable {}
}
"

/-- Contract members the generated code finds instead of std's definitions: a function or a field of
the name a value spells, a function or a field of the name a callee spells, and a constructor that
has its data type's name. Each position and related definition match the Rust compiler's
diagnostic. -/
private def generatedMembers := "pragma solcore;
import * from std;
import * from std.dispatch;

// A contract member that the generated code finds instead of std's definition.
contract A {
    function fallback_default_implementation() {}
}
contract B {
    function Contract() {}
    function take(x: uint256) public {}
}
contract D {
    Method: word;
    function take(x: uint256) public {}
}
contract E {
    fallback_default_implementation: word;
    function fallback_default_implementation() {}
}
contract F {
    enum Method {
        Method(word)
    }
    function take(x: uint256) public {}
}
"

/-- Public functions whose selector signatures have an array through an alias, a contract's alias
and a data type's field, with `MethodElement` replaced. Positions match those reported by the Rust
compiler. -/
private def generatedElements := "pragma solcore;
import * from std;
import * from std.dispatch hiding { MethodElement };
import * from std.Generic;
import * from std.ABIGeneric;

trait MethodElement<t> {}

// A method whose selector signature has an array needs std's MethodElement,
// through an alias, a contract's alias or a data type's field.
type Vector = uint256[];
struct Holder {
    items: uint256[];
    count: uint256;
}
struct Plain {
    count: uint256;
}
contract C {
    type Local = uint256[];
    function viaAlias(x: Vector) public {}
    function viaLocal(x: Local) public {}
    function viaField(x: Holder) public {}
    function plain(x: Plain) public {}
}
"

/-- A contract's alias of the type the generated code names: of std's definition, directly or
through a module's alias, and of another type. The position matches the Rust compiler's
diagnostic. -/
private def generatedAliases := "pragma solcore;
import * from std;
import * from std.dispatch;
import { NonPayable as Flag } from std.dispatch;

type Same = NonPayable;
enum Other {}

// A contract's alias of std's definition is std's definition to the generated
// code; an alias of another type is not.
contract C {
    type NonPayable = Flag;
    function take(x: uint256) public {}
}
contract D {
    type NonPayable = Same;
    function take(x: uint256) public {}
}
contract E {
    type NonPayable = Other;
    function take(x: uint256) public {}
}
"

/-- A callee finds the module's function before the contract's field. -/
private def generatedModuleFirst := "pragma solcore;
import * from std;
import * from std.dispatch;

// A called name finds the module's function before the contract's field.
function Contract() {}

contract C {
    Contract: word;
    function take(x: uint256) public {}
}
"

/-- The diagnostics of `GeneratedNames.program` on the loaded program are the snapshot's. -/
private def expectGenerated (name : String) (sources : List (String × String))
    (expected : List String) (profile : SourceProfile := .compiler) : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard
    (generatedStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  let found := (SourceChecks.GeneratedNames.program { loaded.environment with profile }).map
    (located sources)
  unless found.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {found}"

/-- As `expectGenerated`, each diagnostic with the line and column of the definition it relates. -/
private def expectGeneratedRelated (name : String) (sources : List (String × String))
    (expected : List String) : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard
    (generatedStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  let found := (SourceChecks.GeneratedNames.program loaded.environment).map fun d =>
    let related := match d.related with
      | some span =>
        let text := ((sources.find? (·.1 == span.source.path)).map (·.2)).getD ""
        let (line, column) := position text span.startByte
        s!" ~ {line}:{column}"
      | none => ""
    located sources d ++ related
  unless found.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {found}"

/-- Rule: a name the generated code of a contract spells that resolves to a definition other than
std's (`SC0239`), at the member whose generated code needs it, the contract's own members
included. -/
private def generatedNames : Except String Unit := do
  expectGenerated "marker" [("main.sol", generatedMarker)] ["SC0239 main.sol:12:14"]
  expectGenerated "dispatch" [("main.sol", generatedDispatch)] ["SC0239 main.sol:8:14"]
  expectGenerated "spelling" [("main.sol", generatedSpelling)]
    ["SC0239 main.sol:9:14", "SC0239 main.sol:10:14", "SC0239 main.sol:10:14"]
  expectGenerated "decoder" [("main.sol", generatedDecoder)]
    ["SC0239 main.sol:14:5", "SC0239 main.sol:14:5", "SC0239 main.sol:14:5",
      "SC0239 main.sol:14:5", "SC0239 main.sol:14:5"]
  expectGenerated "constructor" [("main.sol", generatedConstructor)] ["SC0239 main.sol:10:5"]
  expectGenerated "canonical" [("main.sol", generatedCanonical)] []
  expectGeneratedRelated "members" [("main.sol", generatedMembers)]
    ["SC0239 main.sol:6:10 ~ 7:14", "SC0239 main.sol:11:14 ~ 10:14",
      "SC0239 main.sol:15:14 ~ 14:5", "SC0239 main.sol:17:10 ~ 18:5",
      "SC0239 main.sol:25:14 ~ 23:9"]
  expectGeneratedRelated "module_first" [("main.sol", generatedModuleFirst)]
    ["SC0239 main.sol:10:14 ~ 6:10"]
  expectGeneratedRelated "aliases" [("main.sol", generatedAliases)]
    ["SC0239 main.sol:21:14 ~ 20:10"]
  -- Bracket syntax names std's `DynArray` in the full-source profile, which the checks run in.
  expectGenerated "elements" [("main.sol", generatedElements)]
    ["SC0239 main.sol:21:14", "SC0239 main.sol:22:14", "SC0239 main.sol:23:14"] .fullSource

run_cmd if let .error e := generatedNames then throwError "{e}"

/-- `typeck/generated_dispatch_requires_explicit_imports`, which imports nothing. -/
private def generatedNoImports := "pragma solcore;

contract C {
    function echo(value: uint256) public returns (uint256) {
        return value;
    }
}
"

/-- Variants without std: a payable and a plain public function beside one that is not public; a
constructor with a parameter and a fallback; tuples and a payable fallback; a runtime `main`; a
fallback alone. Each list matches the Rust compiler's diagnostics. -/
private def generatedPayabilities := "pragma solcore;

contract C {
    function f(x: word) public payable returns (word) {
        return x;
    }
    function g(x: word) public {
    }
    function h() {
    }
}
"

private def generatedConstructorFallback := "pragma solcore;

contract C {
    constructor(x: word) {
    }
    function f() public {
    }
    fallback() {
    }
}
"

private def generatedTuples := "pragma solcore;

contract C {
    constructor(x: (word, word)) {
    }
    function f(x: (word, word)) public returns ((word, word)) {
        return x;
    }
    fallback() payable {
    }
}
"

private def generatedRuntimeMain := "pragma solcore;

contract C {
    function main() {
    }
}
"

/-- `generatedTuples` with std and `std.dispatch` imported: every name its generated code spells
names something, so nothing is refused. -/
private def generatedDefined := "pragma solcore;
import * from std;
import * from std.dispatch;

contract C {
    constructor(x: (word, word)) {
    }
    function f(x: (word, word)) public returns ((word, word)) {
        return x;
    }
    fallback() payable {
    }
}
"

/-- Two programs that import nothing from std: an empty contract, and a contract with one public
function. -/
private def generatedNoStd := "pragma solcore; contract C {}
"

private def generatedNoStdFunction := "pragma solcore; contract C { function f() public {} }
"

private def generatedFallbackOnly := "pragma solcore;

contract C {
    fallback() {
    }
}
"

/-- The diagnostics of `SourceChecks.declarations` on the loaded program, over the std of
`expectGenerated`, in the full-source profile, are the snapshot's. -/
private def expectUndefined (name : String) (sources : List (String × String))
    (expected : List String) : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard
    (generatedStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  let environment := { loaded.environment with profile := .fullSource }
  addedAgrees name environment
  let found := (SourceChecks.declarations environment).map (located sources)
  unless found.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·) do throw s!"{name}: found {found}"

/-- Rule: a name the generated code of a contract spells that names nothing in the module, where the
Rust compiler reports it during name resolution: `SC0101` for a value, `SC0103` for a type, `SC0105`
for a trait, with the declaration checks. The diagnostics match the snapshot and the Rust compiler's
output, excluding written types (`uint256` in the fixture) and the ABI (`SC0231`). -/
private def undefinedGeneratedNames : Except String Unit := do
  expectUndefined "generated_dispatch_requires_explicit_imports" [("main.sol", generatedNoImports)]
    ["SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0103 main.sol:3:10", "SC0103 main.sol:3:10", "SC0103 main.sol:4:5",
      "SC0103 main.sol:4:5", "SC0103 main.sol:4:5", "SC0105 main.sol:4:5"]
  expectUndefined "no_std" [("main.sol", generatedNoStd)]
    ["SC0101 main.sol:1:26", "SC0101 main.sol:1:26", "SC0101 main.sol:1:26",
      "SC0101 main.sol:1:26", "SC0101 main.sol:1:26", "SC0103 main.sol:1:26",
      "SC0103 main.sol:1:26"]
  expectUndefined "no_std_function" [("main.sol", generatedNoStdFunction)]
    ["SC0101 main.sol:1:26", "SC0101 main.sol:1:26", "SC0101 main.sol:1:26",
      "SC0101 main.sol:1:26", "SC0101 main.sol:1:26", "SC0101 main.sol:1:26",
      "SC0103 main.sol:1:26", "SC0103 main.sol:1:26", "SC0103 main.sol:1:30",
      "SC0103 main.sol:1:30", "SC0103 main.sol:1:30", "SC0105 main.sol:1:30"]
  expectUndefined "payabilities" [("main.sol", generatedPayabilities)]
    ["SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0103 main.sol:3:10", "SC0103 main.sol:3:10", "SC0103 main.sol:4:5",
      "SC0103 main.sol:4:5", "SC0103 main.sol:4:5", "SC0105 main.sol:4:5", "SC0103 main.sol:7:5",
      "SC0103 main.sol:7:5", "SC0103 main.sol:7:5", "SC0105 main.sol:7:5"]
  expectUndefined "constructor_fallback" [("main.sol", generatedConstructorFallback)]
    ["SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0103 main.sol:3:10",
      "SC0103 main.sol:3:10", "SC0101 main.sol:4:5", "SC0101 main.sol:4:5",
      "SC0101 main.sol:4:5", "SC0103 main.sol:4:5", "SC0103 main.sol:4:5", "SC0103 main.sol:4:5",
      "SC0103 main.sol:4:5", "SC0103 main.sol:6:5", "SC0103 main.sol:6:5", "SC0103 main.sol:6:5",
      "SC0105 main.sol:6:5"]
  expectUndefined "tuples" [("main.sol", generatedTuples)]
    ["SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0103 main.sol:3:10",
      "SC0103 main.sol:3:10", "SC0101 main.sol:4:5", "SC0101 main.sol:4:5",
      "SC0101 main.sol:4:5", "SC0103 main.sol:4:5", "SC0103 main.sol:4:5", "SC0103 main.sol:4:5",
      "SC0103 main.sol:4:5", "SC0103 main.sol:4:5", "SC0101 main.sol:6:5", "SC0103 main.sol:6:5",
      "SC0103 main.sol:6:5", "SC0103 main.sol:6:5", "SC0103 main.sol:6:5", "SC0105 main.sol:6:5"]
  expectUndefined "runtime_main" [("main.sol", generatedRuntimeMain)] []
  expectUndefined "defined" [("main.sol", generatedDefined)] []
  expectUndefined "fallback_only" [("main.sol", generatedFallbackOnly)]
    ["SC0101 main.sol:3:10", "SC0101 main.sol:3:10", "SC0101 main.sol:3:10",
      "SC0101 main.sol:3:10", "SC0103 main.sol:3:10", "SC0103 main.sol:3:10"]

run_cmd if let .error e := undefinedGeneratedNames then throwError "{e}"

/-- `typeck/ok_and_or_bool_operands`. -/
private def andOrBoolOperands := "pragma solcore;

function and(x: word, y: word) returns (bool) {
    return true;
}

function or(x: word, y: word) returns (bool) {
    return true;
}

function conjunction(x: bool) returns (bool) {
    let lhs = .true && x;
    let rhs = x && .false;
    return lhs || rhs;
}

function disjunction(x: bool) returns (bool) {
    let lhs = .false || x;
    let rhs = x || .true;
    return lhs && rhs;
}

contract C {
    function main() public returns (bool) {
        return (.true && .false) || disjunction(conjunction(.true));
    }
}
"

/-- Rule: `.true` and `.false` as operands of `&&` and `||` are the booleans. -/
private def booleanOperands : Except String Unit := do
  expect "ok_and_or_bool_operands" noStd [("main.sol", andOrBoolOperands)] []

run_cmd if let .error e := booleanOperands then throwError "{e}"



/-- A std with `Add` and `Mul` at `word`, std's `string` type and its `strlenLit`. -/
private def addMulString := "pragma solcore;
export { Add, Mul, string, strlenLit };
trait Add<t> {
    function add(l: t, r: t) returns (t);
}
trait Mul<t> {
    function mul(l: t, r: t) returns (t);
}
impl Add<word> {
    function add(l: word, r: word) returns (word) {
        return l;
    }
}
impl Mul<word> {
    function mul(l: word, r: word) returns (word) {
        return l;
    }
}
enum string {}
function strlenLit(comptime a: string) returns (word) {
    return 0;
}
"

/-- `typeck/comptime_binding_types`. -/
private def comptimeBindingTypes := "pragma solcore;

// Bindings of `comptime` type without a `comptime` annotation: a `let` whose
// initializer is of `comptime` type, a `let` or a parameter of a type known
// only while compiling (`integer`, `string`), and a name bound by a pattern
// over a scrutinee of `comptime` type. Every assignment to one is refused
// (SC0257); reading one, and copying it into a runtime binding, is not.
import * from std;

struct P {
    x: word;
    y: word;
}
enum Pair {
    Pair(word, word)
}
enum Box<a> {
    Box(a)
}
type StaticPair = comptime<Pair>;

function takeStatic(comptime s: word) returns (word) {
    return s;
}

function makePair() returns (comptime<Pair>) {
    return Pair(4, 5);
}

// (a) A `let` without annotation, initialized from a `comptime` value.
function copies(input: word) returns (word) {
    let p: comptime<word> = 1;
    let q = p;
    q = 3;
    q += 1;
    assembly {
        q := 4
    }
    let s: comptime<P> = P(1, 2);
    let t = s;
    t.x = 3;
    let u = makePair();
    u = Pair(1, 2);
    let f: function () returns (word) = lam () -> word {
        q = input;
        return 0;
    };
    return takeStatic(q) + takeStatic(t.y) + f();
}

// (b) A `let` or a parameter of `integer` or `string` type.
function comptimeOnly(n: integer, s: string) returns (word) {
    n = integerAdd(n, 1);
    s = \"cde\";
    let i: integer = 3;
    i = 4;
    i += 1;
    let j = integerAdd(i, 1);
    j = 5;
    let t: string = \"ab\";
    t = \"cd\";
    let g: function (integer) returns (word) = lam (k: integer) -> word {
        k = 2;
        i = 7;
        return wordFromInteger(k);
    };
    return wordFromInteger(i) + strlenLit(t) + g(1);
}

// (c) A name bound by a pattern over a scrutinee of `comptime` type.
function patterns(input: word, comptime c: Pair, d: StaticPair) returns (word) {
    let b: comptime<Pair> = Pair(4, 5);
    match (b) {
        case (Pair(n, m)) {
            n = 3;
            m += input;
            assembly {
                n := 5
            }
        }
    }
    let bb: comptime<Box<P>> = Box(P(1, 2));
    match (bb) {
        case (Box(s)) {
            s.x = input;
        }
    }
    let nested: comptime<Box<Pair>> = Box(Pair(1, 2));
    match (nested) {
        case (Box(Pair(x, y))) {
            y = 3;
        }
    }
    match (makePair()) {
        case (Pair(n, m)) {
            n = input;
        }
    }
    match (c) {
        case (Pair(n, m)) {
            n = 1;
        }
    }
    match (d) {
        case (Pair(n, m)) {
            m = 2;
        }
    }
    let tuple: comptime<(word, word)> = (1, 2);
    match (tuple) {
        case ((v, w)) {
            v = 9;
        }
    }
    return 0;
}

// Accepted: reads, copies into a runtime binding, `takeStatic` of a pattern
// name (also nested), a capture, and a runtime binding written as before.
function accepted(input: word) returns (word) {
    let p: comptime<word> = 1;
    let q = p;
    let r: word = p;
    r = input;
    r += 1;
    let i: integer = 3;
    let j = integerAdd(i, 1);
    let total: word = takeStatic(q) + wordFromInteger(j) + r;
    let b: comptime<Pair> = Pair(4, 5);
    match (b) {
        case (Pair(n, m)) {
            let g: function () returns (word) = lam () -> word {
                return n;
            };
            let copy: word = m;
            copy = input;
            total = total + takeStatic(n) + g() + copy;
        }
    }
    let nested: comptime<Box<Pair>> = Box(Pair(1, 2));
    match (nested) {
        case (Box(Pair(x, y))) {
            total = total + takeStatic(x) + takeStatic(y);
        }
    }
    let runtime: Pair = Pair(input, 2);
    match (runtime) {
        case (Pair(n, m)) {
            n = 3;
            total = total + n + m;
        }
    }
    return total;
}
"

/-- A `let` initialized by a generic function that returns its argument. The Rust compiler
instantiates the type parameter at `comptime<word>`, so `q` is of `comptime` type and `q = 2` is
refused (`SC0257` at 15:5). -/
private def genericComptimeResult := "pragma solcore;

// A `let` initialized by a generic function that returns its argument: the
// compiler instantiates the type parameter at `comptime<word>`, so `q` is of
// `comptime` type and assigning it is refused (SC0257).
import * from std;

function same<t>(x: t) returns (t) {
    return x;
}

function copied() returns (word) {
    let p: comptime<word> = 1;
    let q = same(p);
    q = 2;
    return q;
}
"

/-- A std with the operators' traits at `word` that `inferredComptimeStages` uses. -/
private def operatorStandard := "pragma solcore;
export { Add, Mul, Eq, Ord, lt, not, BitNot, Shl };
trait Add<t> {
    function add(l: t, r: t) returns (t);
}
trait Mul<t> {
    function mul(l: t, r: t) returns (t);
}
trait Eq<a> {
    function eq(x: a, y: a) returns (bool);
}
trait Ord<a> where a: Eq {
    function gt(x: a, y: a) returns (bool);
}
function lt<a>(x: a, y: a) returns (bool) where a: Ord {
    return Ord.gt(y, x);
}
function not(x: bool) returns (bool) {
    return x;
}
trait BitNot<t> {
    function bnot(x: t) returns (t);
}
trait Shl<t, n> {
    function bshl(l: t, r: n) returns (t);
}
impl Add<word> {
    function add(l: word, r: word) returns (word) {
        return l;
    }
}
impl Mul<word> {
    function mul(l: word, r: word) returns (word) {
        return l;
    }
}
impl Eq<word> {
    function eq(x: word, y: word) returns (bool) {
        return true;
    }
}
impl Ord<word> {
    function gt(x: word, y: word) returns (bool) {
        return true;
    }
}
impl BitNot<word> {
    function bnot(x: word) returns (word) {
        return x;
    }
}
impl Shl<word, word> {
    function bshl(l: word, r: word) returns (word) {
        return l;
    }
}
"

/-- Bindings without annotation of `comptime` type by the type inference unifies them with first, in
every form that gives a value's type. Positions match those reported by the Rust compiler. -/
private def inferredComptimeStages := "pragma solcore;

// A binding without annotation takes the type it is first unified with, a
// `comptime<T>` type included, wherever in the body that unification is; an
// assignment to a binding of `comptime` type is refused (SC0257).
import * from std;

struct P {
    x: word;
    y: word;
}
enum Box<a> {
    Box(a)
}
trait C<t> {
    function stage(x: t) returns (comptime<word>);
}
impl C<word> {
    function stage(x: word) returns (comptime<word>) {
        return 1;
    }
}

function same<t>(x: t) returns (t) {
    return x;
}
function pick<t>(x: t, y: t) returns (t) {
    return x;
}
function plainWord(x: word) returns (word) {
    return x;
}
function stage() returns (comptime<word>) {
    return 1;
}
function takeStatic(comptime s: word) returns (word) {
    return s;
}

// Refused: the initializer's type is `comptime<word>`.
function initializers(r: word, c: bool) {
    let p: comptime<word> = 1;
    let a = same(p);
    a = 2;
    let b = pick(p, r);
    b = 2;
    let d = pick(1, p);
    d = 2;
    let e = p + p;
    e = 2;
    let f = 1 + p;
    f = 2;
    let g = p * 2 + 3;
    g = 2;
    let h = c ? 1 : p;
    h = 2;
    let i = ~p;
    i = 2;
    let j = p << 1;
    j = 2;
    let l = pick(same(p), 3);
    l = 2;
}

// Refused: a field of a `comptime` value, a method or a function value whose
// result is `comptime`, a shadowing `let`, and a lambda's result.
function results() {
    let s: comptime<P> = P(1, 2);
    let a = s.x;
    a = 2;
    let w: word = 1;
    let b = C.stage(w);
    b = 2;
    let c = w.stage();
    c = 2;
    let g = stage;
    let d = g();
    d = 2;
    let p: comptime<word> = 1;
    let f = lam (x) {
        return x;
    };
    let e = f(p);
    e = 2;
}

// Refused: a pattern's names over the components of `comptime` type.
function patterns(r: word) {
    let p: comptime<word> = 1;
    match (p, p) {
        case (x, y) {
            x = 2;
        }
    }
    let q = (p, p);
    match (q) {
        case (x, y) {
            y = 2;
        }
    }
    q = (1, 2);
    let u = same((p, r));
    match (u) {
        case (x, y) {
            x = 2;
            y = 3;
        }
    }
    let v = Box(p);
    match (v) {
        case Box(x) {
            x = 2;
        }
    }
    match ((p, p)) {
        case (x, y) {
            x = 2;
        }
    }
    match (r, p) {
        case (x, y) {
            x = 2;
            y = 3;
        }
    }
}

// Refused: a literal's binding unified with a `comptime` type later: by an
// operator, an assignment, an argument, a return, a loop's condition or a
// lambda's body. Each assignment to it is refused, also one before.
function later(c: bool) {
    let p: comptime<word> = 1;
    let a = 1;
    let b = a + p;
    a = 2;
    let d = 1;
    d = p;
    let e = 1;
    e = 2;
    let t = takeStatic(e);
    let f = 1;
    if (f == p) {}
    f = 2;
    let g = 1;
    g += p;
    for (let i = 0; i < p; i += 1) {}
    let h = 1;
    if (c) {
        h = 3;
    } else {
        h = p;
    }
    let j = 1;
    let k = j;
    k = p;
    j = 2;
    let l = 1;
    let m = lam () {
        return l + p;
    };
    l = 2;
}

// Refused before inference, where a name of `comptime` type initializes a
// binding or is a match's only scrutinee.
function copies() {
    let p: comptime<word> = 1;
    let k = (p);
    k = 2;
    let m = k;
    m = 2;
    {
        let p = p;
        p = 2;
    }
    let t: comptime<(word, word)> = (1, 2);
    match (t) {
        case (x, y) {
            x = 2;
        }
    }
}

function returned() returns (comptime<word>) {
    let q = 1;
    q = 2;
    return q;
}

// Refused at the assembly statement.
function assembled() {
    let p: comptime<word> = 1;
    let q = p;
    assembly {
        q := 2
    }
}

// Accepted: the first type unified is not `comptime`, the result is `bool`, an
// annotation or a runtime parameter's type comes first, or a lambda's
// parameter is instantiated at the call.
function accepted(r: word, c: bool) {
    let p: comptime<word> = 1;
    let a = pick(r, p);
    a = 2;
    let b = r + p;
    b = 2;
    let d = p < p;
    d = true;
    let e = c ? r : p;
    e = 2;
    let f = plainWord(p);
    f = 2;
    let g = 1;
    let h: word = g;
    g = 2;
    let i = 1;
    let j = pick(i, r);
    let k = i + p;
    i = 2;
    let l = !(p == p);
    l = false;
    let m = lam (x) {
        x = 2;
        return x;
    };
    let n = m(p);
}
"

/-- A std with `memory` and `DynArray`, which bracket syntax names, and `Add`. -/
private def arrayStandard := "pragma solcore;
export { Add, memory, DynArray };
trait Add<t> {
    function add(l: t, r: t) returns (t);
}
enum memory<t> {
    memory(word)
}
enum DynArray<t> {
    DynArray(word)
}
"

/-- Refused by the signatures alone, at an unknown `DynArray`. -/
private def expectNoDynArray (name : String) (sources : List (String × String)) :
    Except String Unit := do
  let (found, others) ← check arrayStandard sources
  unless found.isEmpty && others.length == 1 &&
      ((reprStr others).splitOn "unknownTypeName [\"DynArray\"]").length == 2 do
    throw s!"{name}: found {found}, refused {reprStr others}"

/-- Rule: bracket syntax names std's `memory` and `DynArray` only when the program loads std's root
module, that is when its entry reaches it through imports; otherwise `DynArray` is an unknown type
name, as the Rust compiler reports at 2:14 and 2:15 (`SC0103`, "undefined type constructor:
DynArray"). One selected name imported from std is enough. -/
private def arraysNeedStd : Except String Unit := do
  expectNoDynArray "array_without_std" [("main.sol", "pragma solcore;\nfunction f(a:word[]) {}\n")]
  expectNoDynArray "array_field_without_std" [("main.sol", "pragma solcore;\nenum E { Wrap(E[]) }\n")]
  expect "array_with_selected_std" arrayStandard
    [("main.sol", "pragma solcore;\nimport { Add } from std;\nfunction f(a:word[]) {}\n")] []

run_cmd if let .error e := arraysNeedStd then throwError "{e}"

/-- Rule: an unannotated `let` initialized from a value of `comptime` type, and a name a pattern
binds over a scrutinee of `comptime` type, are of `comptime` type (`SC0257`). -/
private def comptimeBindings : Except String Unit := do
  expect "comptime_binding_types" addMulString [("main.sol", comptimeBindingTypes)]
    ["SC0257 main.sol:34:5", "SC0257 main.sol:35:5", "SC0257 main.sol:37:9",
      "SC0257 main.sol:41:5", "SC0257 main.sol:43:5", "SC0257 main.sol:45:9",
      "SC0257 main.sol:53:5", "SC0257 main.sol:54:5", "SC0257 main.sol:56:5",
      "SC0257 main.sol:57:5", "SC0257 main.sol:59:5", "SC0257 main.sol:61:5",
      "SC0257 main.sol:63:9", "SC0257 main.sol:64:9", "SC0257 main.sol:75:13",
      "SC0257 main.sol:76:13", "SC0257 main.sol:78:17", "SC0257 main.sol:85:13",
      "SC0257 main.sol:91:13", "SC0257 main.sol:96:13", "SC0257 main.sol:101:13",
      "SC0257 main.sol:106:13", "SC0257 main.sol:112:13"]
  expect "generic_comptime_result" noStd [("main.sol", genericComptimeResult)]
    ["SC0257 main.sol:15:5"]
  expect "inferred_comptime_stages" operatorStandard [("main.sol", inferredComptimeStages)]
    ["SC0257 main.sol:44:5", "SC0257 main.sol:46:5", "SC0257 main.sol:48:5",
     "SC0257 main.sol:50:5", "SC0257 main.sol:52:5", "SC0257 main.sol:54:5",
     "SC0257 main.sol:56:5", "SC0257 main.sol:58:5", "SC0257 main.sol:60:5",
     "SC0257 main.sol:62:5", "SC0257 main.sol:70:5", "SC0257 main.sol:73:5",
     "SC0257 main.sol:75:5", "SC0257 main.sol:78:5", "SC0257 main.sol:84:5",
     "SC0257 main.sol:92:13", "SC0257 main.sol:98:13", "SC0257 main.sol:105:13",
     "SC0257 main.sol:112:13", "SC0257 main.sol:117:13", "SC0257 main.sol:123:13",
     "SC0257 main.sol:135:5", "SC0257 main.sol:137:5", "SC0257 main.sol:139:5",
     "SC0257 main.sol:143:5", "SC0257 main.sol:145:5", "SC0257 main.sol:146:28",
     "SC0257 main.sol:149:9", "SC0257 main.sol:151:9", "SC0257 main.sol:155:5",
     "SC0257 main.sol:156:5", "SC0257 main.sol:161:5", "SC0257 main.sol:169:5",
     "SC0257 main.sol:171:5", "SC0257 main.sol:174:9", "SC0257 main.sol:179:13",
     "SC0257 main.sol:186:5", "SC0257 main.sol:195:9"]

run_cmd if let .error e := comptimeBindings then throwError "{e}"

/-- An assignment to a binding of `comptime` type, written as a statement. -/
private def assignmentStatements := "pragma solcore;

function f() returns (word) {
    let p: comptime<word> = 1;
    p = 3;
    p ~=;
    assembly {
        p := 4
    }
    return p;
}
"

/-- The text a diagnostic's span covers. -/
private def spanText (text : String) (d : SourceChecks.Diagnostic) : String :=
  (String.fromUTF8? (text.toUTF8.extract d.span.startByte d.span.endByte)).getD ""

/-- Rule: `SC0257` covers the assignment statement, its `;` included, and an assembly assignment
statement, as the compiler's does. -/
private def assignmentSpans : Except String Unit := do
  match FullSourceChecking.checkProgram (← load noStd [("main.sol", assignmentStatements)]) with
  | .ok _ => throw "assignment_spans: accepted"
  | .error errors =>
    let found := errors.flatMap diagnosticsOf |>.map (spanText assignmentStatements)
    unless found.mergeSort (· ≤ ·) == ["p := 4", "p = 3;", "p ~=;"] do
      throw s!"assignment_spans: found {found}"

run_cmd if let .error e := assignmentSpans then throwError "{e}"

/-! ## The orphan rule (`SC0246`) -/

/-- A std with the declarations the orphan rule's fixtures and probes name, std's
`pragma coherence-wrapper` among them, and the names a contract's generated code spells. -/
private def orphanStandard : List (String × String) :=
  [("std.sol", "pragma solcore;

pragma coherence-wrapper ABIDecoder, storage;

export { uint256(*), Proxy(*), storage(*), mapping(*), array(*), CalldataWordReader(*),
    ABIDecoder(*), ABIAttribs, ABIEncode, ABIDecode, StorageSize, CanWrite, CanStore, Typedef,
    LValueIdxAccess, Assign, ArrayPush, assignRef, string, memory(*), bytes, MemoryWordReader,
    abi_decode };

enum uint256 {
    uint256(word)
}

enum string {}

enum memory<t> {
    memory(word)
}

enum bytes {}

enum MemoryWordReader {}

function abi_decode(s: memory<bytes>, p: Proxy<word>, r: Proxy<MemoryWordReader>) returns (word) {
    return 0;
}

enum Proxy<t> {
    Proxy
}

enum storage<t> {
    storage(word)
}

enum mapping<member, index> {
    mapping(word)
}

enum array<member> {
    array(word)
}

enum CalldataWordReader {
    CalldataWordReader(word)
}

enum ABIDecoder<ty, reader> {
    ABIDecoder(reader)
}

trait Typedef<abs, rep> {
    function abs(x: rep) returns (abs);
    function rep(x: abs) returns (rep);
}

trait ABIAttribs<self> {
    function headSize(ty: Proxy<self>) returns (word);
    function isStatic(ty: Proxy<self>) returns (bool);
}

trait ABIEncode<self> {
    function encodeInto(x: self, basePtr: word, offset: word, tail: word) returns (word);
}

trait ABIDecode<decoder, decoded> {
    function decode(ptr: decoder, currentHeadOffset: word) returns (decoded);
}

trait StorageSize<self> {
    function size(x: Proxy<self>) returns (word);
}

trait CanWrite<a, b> {
    function write(r: a, v: b) returns (());
}

trait CanStore<a, b> {
    function store(r: a, v: b) returns (()) where a: CanWrite<b>;
    function load(r: a) returns (b);
}

trait LValueIdxAccess<col_idx, ref> {
    function lookup(ci: col_idx) returns (ref);
}

trait Assign<lhs, rhs> {
    function assign(l: lhs, r: rhs) returns (());
}

trait ArrayPush<self, elem> {
    function push(arr: self, val: elem) returns (());
}

function assignRef<r, v>(ref: r, val: v) returns (()) where r: Assign<v> {
    Assign.assign(ref, val);
}
"),
    ("dispatch.sol", "pragma solcore;

import * from std;

export { Contract(*), Method(*), Fallback(*), SigString, TupleValue(*), Payable, NonPayable,
    RunContract, fallback_default_implementation };

enum Contract<methods, fb> {
    Contract(methods, fb)
}

enum Method<name, payability, args, rets, fn> {
    Method(Proxy<name>, Proxy<payability>, Proxy<args>, Proxy<rets>, fn)
}

enum Fallback<payability, args, rets, fn> {
    Fallback(Proxy<payability>, Proxy<args>, Proxy<rets>, fn)
}

trait SigString<t> {
    function sigStr(x: Proxy<t>) returns (string);
}

enum TupleValue<t> {
    TupleValue(t)
}

enum Payable {}

enum NonPayable {}

trait RunContract<c> {
    function exec(v: c) returns (());
}

function fallback_default_implementation() returns (()) {
    return ();
}
"),
    ("opcodes.sol", "pragma solcore;

export { sload, sstore };

function sload(a: word) returns (word) {
    return a;
}

function sstore(a: word, b: word) returns (()) {
    return ();
}
"),
    ("Generic.sol", "pragma solcore;
"),
    ("StorageGeneric.sol", "pragma solcore;
")]

/-- The implementations `checkProgram`'s headers refuse as orphans, each as `file:line` of its
declaration. An error of an earlier header stage, or another signature error, fails the test. -/
private def orphansWith (standard sources : List (String × String)) :
    Except String (List String) := do
  let lib ← (StandardWorkspace.prepareStandard
    (standard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  match FullSourceChecking.checkProgram loaded with
  | .ok _ => return []
  | .error errors =>
    let mut found := []
    for error in errors do
      match error with
      | .prelude _ | .imports _ | .parameters _ | .formation _ =>
        throw s!"refused at headers: {reprStr error}"
      | .signatures es =>
        for e in es do
          match e with
          | .orphanImplementation id =>
            let some d := loaded.environment.declaration? id | throw s!"no declaration {reprStr id}"
            let path := d.source.span.source.path
            let text := (((sources ++ standard).find? (·.1 == path)).map (·.2)).getD ""
            found := found ++ [s!"{path}:{(position text d.source.span.startByte).1}"]
          | _ => throw s!"signature error: {reprStr e}"
      | _ => pure ()
    return found

private def orphansOf (sources : List (String × String)) : Except String (List String) :=
  orphansWith orphanStandard sources

/-- `typeck/ok_manual_abi_decode_unrelated`. -/
private def orphanOkManualAbiDecodeUnrelated : List (String × String) :=
  [("main.sol", "pragma solcore;

import * from std;
import * from std.dispatch;

enum X {
    X(uint256)
}

impl ABIDecode<ABIDecoder<X, CalldataWordReader>, X> {
    function decode(d: ABIDecoder<X, CalldataWordReader>, offset: word) returns (X) {
        return X(uint256(42));
    }
}

contract C {
    constructor(value: uint256) {}

    function hello() public returns (uint256) {
        return uint256(7);
    }
}
")]

/-- `typeck/ok_manual_abi_unrelated_imported`. -/
private def orphanOkManualAbiUnrelatedImported : List (String × String) :=
  [("lib.sol", "pragma solcore;

import * from std;
import * from std.dispatch;

export { unrelated };

enum Encoded {
    Encoded(uint256)
}
enum Decoded {
    Decoded(uint256)
}
enum Layout {
    Layout(uint256)
}

impl ABIEncode<Encoded> {
    function encodeInto(value: Encoded, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}

impl ABIDecode<ABIDecoder<Decoded, CalldataWordReader>, Decoded> {
    function decode(d: ABIDecoder<Decoded, CalldataWordReader>, offset: word) returns (Decoded) {
        return Decoded(uint256(42));
    }
}

impl ABIAttribs<Layout> {
    function headSize(p: Proxy<Layout>) returns (word) {
        return 64;
    }
    function isStatic(p: Proxy<Layout>) returns (bool) {
        return false;
    }
}

function unrelated() {}
"),
    ("main.sol", "pragma solcore;

import * from std;
import * from std.dispatch;
import { unrelated } from lib;

contract C {
    constructor(value: uint256) {}

    function hello() public returns (uint256) {
        return uint256(7);
    }

    fallback() {
        unrelated();
    }
}
")]

/-- `typeck/whole_mapping_write`. -/
private def orphanWholeMappingWrite : List (String × String) :=
  [("main.sol", "pragma solcore;

import * from std;
import * from std.dispatch;
import { sload, sstore } from std.opcodes;

type Map = mapping(uint256 => uint256);

enum ByIndex {
    ByIndex(storage<Map>)
}
impl LValueIdxAccess<(ByIndex, uint256), storage<Map>> {
    function lookup(pair: (ByIndex, uint256)) returns (storage<Map>) {
        match (pair) {
            case (ByIndex(ref), k) {
                return ref;
            }
        }
    }
}

struct Record {
    entries: Map;
}
impl StorageSize<Record> {
    function size(p: Proxy<Record>) returns (word) {
        return 1;
    }
}
impl CanStore<storage<Record>, Record> {
    function load(p: storage<Record>) returns (Record) {
        return Record(mapping(sload(Typedef.rep(p))));
    }
    function store(p: storage<Record>, v: Record) where storage<Record>: CanWrite<Record> {
        CanWrite.write(p, v);
    }
}
impl CanWrite<storage<Record>, Record> {
    function write(p: storage<Record>, v: Record) {
        sstore(Typedef.rep(p), Typedef.rep(v.entries));
    }
}

function put<a, b>(p: a, v: b) where a: CanStore<b>, a: CanWrite<b> {
    CanStore.store(p, v);
}

function missingWrite<a, b>(p: a, v: b) where a: CanStore<b> {
    CanStore.store(p, v);
}

contract C {
    m: Map;
    n: Map;
    nested: mapping(uint256 => Map);
    record: Record;

    constructor() {
        m = n;
    }

    function unused() {
        m = n;
    }
    function claimed() where storage<Map>: CanWrite<storage<Map>> {
        m = n;
    }
    function claimedCall() where storage<Map>: CanWrite<storage<Map>> {
        put(m, n);
    }
    function conditional() public {
        if (false) {
            m = n;
        }
    }
    function element(k: uint256) public {
        nested[k] = n;
    }
    function alias(k: uint256) public {
        let ref = nested;
        ref[k] = n;
    }
    function custom(k: uint256) public {
        let x = ByIndex(m);
        x[k] = n;
    }

    function member() public {
        record.entries = mapping(7);
    }
    function localMember() public {
        let rec: Record = record;
        rec.entries = mapping(7);
    }
    function memberRef() public {
        record.entries = n;
    }
    function store() public {
        CanStore.store(m, n);
    }
    function write() public {
        CanWrite.write(m, n);
    }
    function assign() public {
        Assign.assign(m, n);
    }
    function helper() public {
        assignRef(m, n);
    }
    function generic() public {
        put(m, n);
    }
    function methodValue() public {
        let f: function (storage<Map>, storage<Map>) returns (()) = CanStore.store;
        f(m, n);
    }
    function push() public {
        let a: storage<array<Map>> = storage(7);
        ArrayPush.push(a, m);
    }
}
")]

/-- `typeck/derived_write_readonly_leaf`. -/
private def orphanDerivedWriteReadonlyLeaf : List (String × String) :=
  [("main.sol", "pragma solcore;
pragma no-generic-instance-for ReadOnly;

import * from std;
import * from std.Generic;
import * from std.StorageGeneric;

struct ReadOnly {
    value: word;
}
impl StorageSize<ReadOnly> {
    function size(p: Proxy<ReadOnly>) returns (word) {
        return 1;
    }
}
impl CanStore<storage<ReadOnly>, ReadOnly> {
    function load(p: storage<ReadOnly>) returns (ReadOnly) {
        return ReadOnly(0);
    }
    function store(p: storage<ReadOnly>, v: ReadOnly) where storage<ReadOnly>: CanWrite<ReadOnly> {
        CanWrite.write(p, v);
    }
}

struct Wrapper {
    item: ReadOnly;
}

function read(p: storage<Wrapper>) returns (Wrapper) {
    return CanStore.load(p);
}
function unused(p: storage<Wrapper>, v: Wrapper) {
    CanWrite.write(p, v);
}
")]

/-- `typeck/manual_abi_missing_dispatch_import`. -/
private def orphanManualAbiMissingDispatchImport : List (String × String) :=
  [("main.sol", "pragma solcore;

import * from std;

impl ABIAttribs<word> {
    function headSize(p: Proxy<word>) returns (word) {
        return 32;
    }
    function isStatic(p: Proxy<word>) returns (bool) {
        return true;
    }
}

impl ABIEncode<word> {
    function encodeInto(x: word, base: word, offset: word, tail: word) returns (word) {
        return tail;
    }
}

impl ABIDecode<ABIDecoder<word, CalldataWordReader>, word> {
    function decode(d: ABIDecoder<word, CalldataWordReader>, offset: word) returns (word) {
        return 0;
    }
}

contract C {
    function echo(value: word) public returns (word) {
        return value;
    }
}
")]

/-- An implementation for std's wrapper `ABIDecoder` around a type of `main`. -/
private def orphanAbidecoder : List (String × String) :=
  [("main.sol", "pragma solcore;
import * from std;
import * from std.dispatch;
enum X {
    X(uint256)
}
impl ABIDecode<ABIDecoder<X, CalldataWordReader>, X> {
    function decode(d: ABIDecoder<X, CalldataWordReader>, offset: word) returns (X) {
        return X(uint256(42));
    }
}
")]

/-- An implementation for std's wrapper `storage` around a type of `main`. -/
private def orphanStorage : List (String × String) :=
  [("main.sol", "pragma solcore;
import * from std;
struct Record {
    value: word;
}
impl StorageSize<Record> {
    function size(p: Proxy<Record>) returns (word) {
        return 1;
    }
}
impl CanStore<storage<Record>, Record> {
    function load(p: storage<Record>) returns (Record) {
        return Record(0);
    }
    function store(p: storage<Record>, v: Record) where storage<Record>: CanWrite<Record> {
        CanWrite.write(p, v);
    }
}
")]

/-- A wrapper `lib` declares, around a type of `main`. -/
private def orphanUserwrapper : List (String × String) :=
  [("lib.sol", "pragma solcore;
export { Describe, Box };
pragma coherence-wrapper Box;
enum Box<t> {
    Box(t)
}
trait Describe<a> {
    function describe(x: a) returns (word);
}
"),
    ("main.sol", "pragma solcore;
import { Describe, Box } from lib;
enum X {
    X
}
impl Describe<Box<X>> {
    function describe(x: Box<X>) returns (word) {
        return 1;
    }
}
")]

/-- A tuple whose first element is a type of `main`. -/
private def orphanTuple : List (String × String) :=
  [("lib.sol", "pragma solcore;
export { Describe };
trait Describe<a> {
    function describe(x: a) returns (word);
}
"),
    ("main.sol", "pragma solcore;
import { Describe } from lib;
enum X {
    X
}
impl Describe<(X, word)> {
    function describe(x: (X, word)) returns (word) {
        return 1;
    }
}
")]

/-- std's trait at `word`, away from std. -/
private def orphanBuiltin : List (String × String) :=
  [("main.sol", "pragma solcore;
import * from std;
impl ABIAttribs<word> {
    function headSize(p: Proxy<word>) returns (word) {
        return 32;
    }
    function isStatic(p: Proxy<word>) returns (bool) {
        return true;
    }
}
")]

/-- A trait and two types of another module: `Box` is a coherence wrapper there, `Plain` is not. -/
private def orphanLib := "pragma solcore;
export { Describe, Mark, Box, Plain };
pragma coherence-wrapper Box;
enum Box<t> {
    Box(t)
}
enum Plain<t> {
    Plain(t)
}
trait Describe<a> {
    function describe(x: a) returns (word);
}
trait Mark<a> {}
"

/-- Implementations in `main` of `lib`'s `Describe`: the walk's owners decide each. -/
private def orphanWalk := "pragma solcore;
import { Describe, Mark, Box, Plain } from lib;
enum X {
    X
}
impl Describe<Box<Box<X>>> {
    function describe(x: Box<Box<X>>) returns (word) {
        return 1;
    }
}
impl Describe<(Box<X>, word)> {
    function describe(x: (Box<X>, word)) returns (word) {
        return 1;
    }
}
impl Mark<comptime<X>> {}
impl Describe<Box<word>> {
    function describe(x: Box<word>) returns (word) {
        return 1;
    }
}
impl Describe<Plain<X>> {
    function describe(x: Plain<X>) returns (word) {
        return 1;
    }
}
impl Describe<(word, X)> {
    function describe(x: (word, X)) returns (word) {
        return 1;
    }
}
"

/-- `main` names `lib`'s `Plain` a coherence wrapper: only the defining module's pragma counts. -/
private def orphanForeignPragma := "pragma solcore;
pragma coherence-wrapper Plain;
import { Describe, Plain } from lib;
enum X {
    X
}
impl Describe<Plain<X>> {
    function describe(x: Plain<X>) returns (word) {
        return 1;
    }
}
"

/-- std's modules: a trait in the root, a type in `Shown`, an implementation in `Shows`, which
the root imports, and one in `Far`, which no module imports. -/
private def stdSplit : List (String × String) :=
  [("std.sol", "pragma solcore;
export { Show };
import * from std.Shown;
import * from std.Shows;
trait Show<a> {
    function show(x: a) returns (word);
}
"), ("Shown.sol", "pragma solcore;
export { Y };
enum Y {
    Y
}
"), ("Shows.sol", "pragma solcore;
import { Show } from std;
import { Y } from std.Shown;
impl Show<Y> {
    function show(x: Y) returns (word) {
        return 1;
    }
}
"), ("Far.sol", "pragma solcore;
import { Show } from std;
import { Y } from std.Shown;
impl Show<(Y, word)> {
    function show(x: (Y, word)) returns (word) {
        return 1;
    }
}
")]

/-- Rule: an implementation sits next to one of its owners, its trait unless built in and each
user-defined type the coherence walk meets on its subject (through a type its own module names in
`pragma coherence-wrapper`, to its first type argument; a tuple, to its first element;
`comptime<t>`, to `t`), and std's modules are not one unit. The compiler gives no `SC0246` in
`manual_abi_missing_dispatch_import`, whose module has name resolution diagnostics, which skip the
check there: the declaration checks refuse it first, with the generated code's undefined names. -/
private def orphanRule : Except String Unit := do
  let found ← orphansOf orphanOkManualAbiDecodeUnrelated
  unless found == [] do throw s!"typeck/ok_manual_abi_decode_unrelated: orphans at {found}"
  let found ← orphansOf orphanOkManualAbiUnrelatedImported
  unless found == [] do throw s!"typeck/ok_manual_abi_unrelated_imported: orphans at {found}"
  let found ← orphansOf orphanWholeMappingWrite
  unless found == [] do throw s!"typeck/whole_mapping_write: orphans at {found}"
  let found ← orphansOf orphanDerivedWriteReadonlyLeaf
  unless found == [] do throw s!"typeck/derived_write_readonly_leaf: orphans at {found}"
  let lib ← (StandardWorkspace.prepareStandard
    (orphanStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let sources := orphanManualAbiMissingDispatchImport
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  match FullSourceChecking.checkProgram loaded with
  | .error [.parameters ds] =>
    let found := (ds.map (located sources)).mergeSort (· ≤ ·)
    let expected := ["SC0101 main.sol:26:10", "SC0101 main.sol:26:10", "SC0101 main.sol:26:10",
      "SC0101 main.sol:26:10", "SC0101 main.sol:26:10", "SC0103 main.sol:26:10",
      "SC0103 main.sol:27:5", "SC0105 main.sol:27:5"]
    unless found == expected do
      throw s!"typeck/manual_abi_missing_dispatch_import: found {found}"
  | .error errors =>
    throw s!"typeck/manual_abi_missing_dispatch_import: {(reprStr errors).take 2000}"
  | .ok _ => throw "typeck/manual_abi_missing_dispatch_import: accepted"
  let found ← orphansOf orphanAbidecoder
  unless found == [] do throw s!"abidecoder: orphans at {found}"
  let found ← orphansOf orphanStorage
  unless found == [] do throw s!"storage: orphans at {found}"
  let found ← orphansOf orphanUserwrapper
  unless found == [] do throw s!"userwrapper: orphans at {found}"
  let found ← orphansOf orphanTuple
  unless found == [] do throw s!"tuple: orphans at {found}"
  let found ← orphansOf orphanBuiltin
  unless found == ["main.sol:3"] do throw s!"builtin: orphans at {found}"
  let found ← orphansOf [("lib.sol", orphanLib), ("main.sol", orphanWalk)]
  unless found == ["main.sol:17", "main.sol:22", "main.sol:27"] do throw s!"walk: orphans at {found}"
  let found ← orphansOf [("lib.sol", orphanLib), ("main.sol", orphanForeignPragma)]
  unless found == ["main.sol:7"] do throw s!"foreign pragma: orphans at {found}"
  let found ← orphansWith stdSplit [("main.sol", "pragma solcore;")]
  unless found == ["Far.sol:4"] do throw s!"std's modules: orphans at {found}"

run_cmd if let .error e := orphanRule then throwError "{e}"

/-- `typeck`'s orphan at a builtin type, away from the trait's module, without std. -/
private def orphanHead : List (String × String) :=
  [("owner.sol", "pragma solcore;
export { X };
trait X<t> {}
"), ("main.sol", "pragma solcore;
import { X } from owner;
impl X<word> {}
")]

/-- Rule: an orphan's diagnostic (`signatureDiagnostic`) is `SC0246` at the implementation's head,
`X<word>`, as the Rust compiler reports it. -/
private def orphanDiagnosticRule : Except String Unit := do
  let lib ← (StandardWorkspace.prepareStandard [⟨"std.sol", noStd⟩]).mapError reprStr
  let loaded ← (StandardWorkspace.load
    ⟨"main.sol", orphanHead.map fun (path, text) => ⟨path, text⟩, []⟩ lib).mapError reprStr
  match FullSourceChecking.checkProgram loaded with
  | .error [.signatures es] =>
    let ds := es.filterMap (SourceChecks.signatureDiagnostic loaded.environment)
    let found := ds.map fun d => s!"{located orphanHead d} {d.span.endByte - d.span.startByte}"
    unless found == ["SC0246 main.sol:3:6 7"] do throw s!"orphan head: found {found}"
  | .error errors => throw s!"orphan head: {(reprStr errors).take 2000}"
  | .ok _ => throw "orphan head: accepted"

run_cmd if let .error e := orphanDiagnosticRule then throwError "{e}"

/-! ## A data type must not contain itself (`SC0261`) -/

/-- A std with types that hold a `word` and store no parameter, as std's do. -/
private def recursionStandard : List (String × String) :=
  [("std.sol", "pragma solcore;

export { memory(*), DynArray(*), uint256(*) };

enum memory<t> {
    memory(word)
}

enum DynArray<t> {
    DynArray(word)
}

enum uint256 {
    uint256(word)
}
"),
    ("dispatch.sol", "pragma solcore;
")]

/-- The `SC0261` diagnostics of `SourceChecks.declarations`, each as
`code file:line:column message`, the message's first line. -/
private def recursionsOf (sources : List (String × String)) : Except String (List String) := do
  let lib ← (StandardWorkspace.prepareStandard
    (recursionStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  addedAgrees "recursion" loaded.environment
  return ((SourceChecks.declarations loaded.environment).filter (·.code == "SC0261")).map
    fun d => s!"{located sources d} {(d.message.splitOn "\n").headD ""}"

/-- The notes of the `SC0261` diagnostics of `SourceChecks.declarations`, each after its file:
the message's lines after the first. -/
private def recursionNotesOf (sources : List (String × String)) : Except String (List String) := do
  let lib ← (StandardWorkspace.prepareStandard
    (recursionStandard.map fun (path, text) => ⟨path, text⟩)).mapError reprStr
  let loaded ← (StandardWorkspace.load ⟨"main.sol", sources.map fun (path, text) => ⟨path, text⟩, []⟩
    lib).mapError reprStr
  return ((SourceChecks.declarations loaded.environment).filter (·.code == "SC0261")).flatMap
    fun d => ((d.message.splitOn "\n").drop 1).map fun note => s!"{d.span.source.path} {note}"

/-- `typeck/recursive_data_self` tests the Rust compiler's recursive data rule. -/
private def recursiveDataSelf : List (String × String) :=
  [("main.sol", "pragma solcore;

import * from std;
import * from std.dispatch;

enum List {
    Nil,
    Cons(word, List)
}

struct Node {
    value: word;
    next: Node;
}

// Holds a recursive type without lying on a cycle: no diagnostic of its own.
enum Holder {
    Holder(List)
}

contract Chains {
    enum Chain {
        End,
        Link(word, Chain)
    }
}
")]

/-- `typeck/mutual_recursive_data` tests the Rust compiler's recursive data rule. -/
private def mutualRecursiveData : List (String × String) :=
  [("main.sol", "pragma solcore;

enum A {
    Nil,
    A(B)
}
enum B {
    B(A)
}

enum D {
    D(C)
}
enum C {
    Nil,
    C(D)
}

enum P {
    P(Q)
}
enum Q {
    Q(word, R)
}
enum R {
    Nil,
    R(P)
}

function f(x: A) returns (word) {
    return 0;
}
")]

/-- `typeck/recursive_data_across_modules` tests the Rust compiler's recursive data rule. -/
private def recursiveDataAcrossModules : List (String × String) :=
  [("main.sol", "pragma solcore;

import { Forest } from forest;
export { Tree };

enum Tree {
    Leaf,
    Node(word, Forest)
}
"),
    ("forest.sol", "pragma solcore;

import { Tree } from main;
export { Forest };

enum Forest {
    Empty,
    Trees(Tree)
}
")]

/-- `typeck/recursive_data_stored_positions` tests the Rust compiler's recursive data rule. -/
private def recursiveDataStoredPositions : List (String × String) :=
  [("main.sol", "pragma solcore;

// `Box` stores its parameter, so a value of `Box<t>` holds a `t`.
enum Box<a> {
    Box(a)
}

enum Boxed {
    Empty,
    Boxed(Box<Boxed>)
}

enum Paired {
    Empty,
    Paired((word, Paired))
}

enum Called {
    Called(function (Called) returns (word))
}

// The argument grows at each step, and `Nest` is stored in itself.
enum Nest<a> {
    Done(a),
    More(Nest<Box<a>>)
}
")]

/-- hir-ty's `ok/typeck/recursive_data_unstored`: no diagnostic. -/
private def recursiveDataUnstored : List (String × String) :=
  [("main.sol", "pragma solcore;

import * from std;

// `memory<t>`, `DynArray<t>` and `Ptr<t>` hold a word, not a value of `t`, so a
// data type may name itself through them.
enum Rose {
    Rose(uint256, memory<DynArray<memory<Rose>>>)
}

enum Left {
    Nil,
    Left(memory<Right>)
}
enum Right {
    Right(memory<Left>)
}

enum Ptr<t> {
    Ptr(word)
}
enum Linked {
    End,
    Link(word, Ptr<Linked>)
}

enum Box<a> {
    Box(a)
}
enum Nest<a> {
    Done(a),
    More(memory<Nest<Box<a>>>)
}

// A field may name a type declared after it.
struct Forward {
    later: Later;
}
struct Later {
    value: word;
}

function size(x: Rose, y: Left, z: Linked, n: Nest<word>, f: Forward) returns (word) {
    return 0;
}
")]

/-- A type alias is read as its expansion, and a contract's own data types are checked in the
contract's scope, through a stored parameter refused and through `memory` accepted. -/
private def recursionAlias : List (String × String) :=
  [("main.sol", "pragma solcore;
enum Box<a> { Box(a) }
type Boxed = Box<A>;
enum A { Z, A(Boxed) }
")]

private def recursionContract : List (String × String) :=
  [("main.sol", "pragma solcore;
import * from std;
enum Box<a> { Box(a) }
contract C {
    enum L { Z, L(Box<L>) }
    enum M { M(memory<M>) }
    function f() {}
}
")]

/-- The span of the field that closes a cycle. -/
private def recursionSpans : List (String × String) := [("main.sol", "pragma solcore;

// The span of the field that closes a cycle: a function type from its keyword
// without a returns clause and from its parameters with one, and a type in
// parentheses at the type itself.
enum One {
    Mk(function(One))
}
enum T {
    Tu((T))
}
enum TT {
    Tu2(((TT)))
}
enum Explicit {
    MkExp(function(Explicit) returns ())
}
enum Long {
    L(function(word) returns (Long))
}
enum Pair {
    P((word, Pair))
}
")]

/-- A field with a part that does not resolve still closes a cycle through its other parts
(SC0261 at 2:20 and 3:24, with SC0103 at the undefined `X`). -/
private def recursionPartlyUnresolved : List (String × String) := [("main.sol", "pragma solcore;
enum Broken { Case((X,Broken)) }
enum TT { More(function(X) returns (TT)) }
")]

/-- Rule: a data type that contains itself, through the stored positions of its fields, is refused
at the first field that leads back to it, one diagnostic for each type on a cycle (`SC0261`).
A position under `memory<t>` and the other types that hold a `word` is not stored. -/
private def recursionRule : Except String Unit := do
  let found ← recursionsOf recursiveDataSelf
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 main.sol:8:16 data type `List` contains itself",
      "SC0261 main.sol:13:11 data type `Node` contains itself",
      "SC0261 main.sol:24:20 data type `Chain` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"recursive_data_self: found {found}"
  let found ← recursionsOf mutualRecursiveData
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 main.sol:5:7 data type `A` contains itself",
      "SC0261 main.sol:8:7 data type `B` contains itself",
      "SC0261 main.sol:12:7 data type `D` contains itself",
      "SC0261 main.sol:16:7 data type `C` contains itself",
      "SC0261 main.sol:20:7 data type `P` contains itself",
      "SC0261 main.sol:23:13 data type `Q` contains itself",
      "SC0261 main.sol:27:7 data type `R` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"mutual_recursive_data: found {found}"
  let found ← recursionsOf recursiveDataAcrossModules
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 forest.sol:8:11 data type `Forest` contains itself",
      "SC0261 main.sol:8:16 data type `Tree` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"recursive_data_across_modules: found {found}"
  let found ← recursionNotesOf recursiveDataAcrossModules
  unless found.mergeSort (· ≤ ·) == ([
      "forest.sol note: `Forest` contains `Tree`, and `Tree` contains `Forest`",
      "main.sol note: `Tree` contains `Forest`, and `Forest` contains `Tree`"] : List String).mergeSort
      (· ≤ ·) do
    throw s!"recursive_data_across_modules: notes {found}"
  let found ← recursionsOf recursiveDataStoredPositions
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 main.sol:10:11 data type `Boxed` contains itself",
      "SC0261 main.sol:15:12 data type `Paired` contains itself",
      "SC0261 main.sol:19:21 data type `Called` contains itself",
      "SC0261 main.sol:25:10 data type `Nest` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"recursive_data_stored_positions: found {found}"
  let found ← recursionsOf recursionSpans
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 main.sol:7:8 data type `One` contains itself",
      "SC0261 main.sol:10:9 data type `T` contains itself",
      "SC0261 main.sol:13:11 data type `TT` contains itself",
      "SC0261 main.sol:16:19 data type `Explicit` contains itself",
      "SC0261 main.sol:19:15 data type `Long` contains itself",
      "SC0261 main.sol:22:7 data type `Pair` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"recursion_spans: found {found}"
  let found ← recursionsOf recursionPartlyUnresolved
  unless found.mergeSort (· ≤ ·) == ([
      "SC0261 main.sol:2:20 data type `Broken` contains itself",
      "SC0261 main.sol:3:24 data type `TT` contains itself"] : List String).mergeSort (· ≤ ·) do
    throw s!"recursion_partly_unresolved: found {found}"
  let found ← recursionsOf recursiveDataUnstored
  unless found.isEmpty do
    throw s!"recursive_data_unstored: found {found}"
  let found ← recursionsOf recursionAlias
  unless found == ["SC0261 main.sol:4:15 data type `A` contains itself"] do
    throw s!"alias: found {found}"
  let found ← recursionsOf recursionContract
  unless found == ["SC0261 main.sol:5:19 data type `L` contains itself"] do
    throw s!"contract scope: found {found}"

run_cmd if let .error e := recursionRule then throwError "{e}"

/-- `typeck/yul_word_validity`. -/
private def yulWordValidity := "pragma solcore;

function cases(n: word) {
    assembly {
        switch n
        case 1 {}
        case 0x01 {}
        case true {}
        switch n
        case false {}
        case \"\" {}
        switch n
        case \"A\" {}
        case 0x4100000000000000000000000000000000000000000000000000000000000000 {}
    }
}

function initializer() {
    assembly {
        for {
            function f() {}
            if 1 {
                function g() {}
            }
        } 0 {} {}
    }
}

function guards(n: word) {
    assembly {
        pop(memoryguard(n))
        pop(memoryguard(true))
        pop(memoryguard(add(1, 2)))
    }
}

function words(n: word) {
    assembly {
        pop(115792089237316195423570985008687907853269984665640564039457584007913129639936)
        switch n
        case 0x10000000000000000000000000000000000000000000000000000000000000000 {}
        case \"123456789012345678901234567890123\" {}
        let live := \"1234567890123456789012345678901é\"
        setimmutable(0, \"id\", \"123456789012345678901234567890123\")
        stop()
        let dead := \"123456789012345678901234567890123\"
    }
}
"

/-- A string literal of 33 bytes at each operand that names an object, an immutable, a library or
verbatim bytecode, and at operands that take a word. The compiler gives the `SC0255` and `SC0256`
`objectNameRule` expects, `SC0211` at 22:9, 31:9 and 32:9, and `SC0245` at 39:18. -/
private def objectNames := "pragma solcore;

function sizes() {
    assembly {
        pop(datasize(\"123456789012345678901234567890123\"))
        pop(dataoffset(\"123456789012345678901234567890123\"))
        stop()
        pop(datasize(\"123456789012345678901234567890123\"))
    }
}

function immutables() {
    assembly {
        pop(loadimmutable(\"123456789012345678901234567890123\"))
        pop(linkersymbol(\"123456789012345678901234567890123\"))
        setimmutable(0, \"123456789012345678901234567890123\", 0)
    }
}

function verbatim() {
    assembly {
        verbatim_1i_0o(\"123456789012345678901234567890123\", 0)
    }
}

function elsewhere() {
    assembly {
        setimmutable(0, \"id\", \"123456789012345678901234567890123\")
        setimmutable(\"123456789012345678901234567890123\", \"id\", 0)
        pop(add(\"123456789012345678901234567890123\", 1))
        verbatim_1i_0o(0, \"123456789012345678901234567890123\")
        verbatim_01i_0o(\"123456789012345678901234567890123\", 0)
        pop(datasize(0x10000000000000000000000000000000000000000000000000000000000000000))
    }
}

function shadowed() {
    assembly {
        function datasize(x) -> y { y := x }
        pop(datasize(\"123456789012345678901234567890123\"))
    }
}
"

/-- Rule: a string literal at an operand that names an object, an immutable, a library or
verbatim bytecode is a name, not a word, so it may exceed 32 bytes; anywhere else it may not
(`SC0256`). -/
private def objectNameRule : Except String Unit := do
  expect "yul_word_validity" noStd [("main.sol", yulWordValidity)]
    ["SC0252 main.sol:7:14", "SC0252 main.sol:8:14", "SC0252 main.sol:11:14",
     "SC0252 main.sol:14:14", "SC0253 main.sol:21:22", "SC0253 main.sol:23:26",
     "SC0254 main.sol:31:25", "SC0254 main.sol:32:25", "SC0254 main.sol:33:25",
     "SC0255 main.sol:39:13", "SC0255 main.sol:41:14", "SC0256 main.sol:42:14",
     "SC0256 main.sol:43:21", "SC0256 main.sol:44:31", "SC0256 main.sol:46:21"]
  let (found, others) ← check noStd [("main.sol", objectNames)]
  unless found == (["SC0256 main.sol:28:31", "SC0256 main.sol:29:22", "SC0256 main.sol:30:17",
      "SC0256 main.sol:31:27", "SC0256 main.sol:32:25", "SC0255 main.sol:33:22",
      "SC0256 main.sol:40:22"] : List String).mergeSort (· ≤ ·) do
    throw s!"object names: found {found}"
  -- Of the bodies the check passes, inference refuses two: it has no `loadimmutable`,
  -- `linkersymbol` or `setimmutable`, which the compiler accepts, and no `verbatim` builtin,
  -- which the compiler refuses too (`SC0211`).
  let refused := others.filterMap fun
    | .function name _ (.inference _) => some name
    | _ => none
  unless refused.length == others.length &&
      refused.mergeSort (· ≤ ·) == ["immutables", "verbatim"] do
    throw s!"object names: refused without a code: {reprStr others}"

run_cmd if let .error e := objectNameRule then throwError "{e}"

end Solcore.Test.SourceRules
