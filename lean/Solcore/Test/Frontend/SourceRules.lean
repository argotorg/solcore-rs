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
lambda parameter that shadows a `comptime` local, and a copy of a runtime local. The positions
are the pinned compiler's on this program. -/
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

end Solcore.Test.SourceRules
