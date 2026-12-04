import Solcore.Prove.Eval
import Solcore.Frontend.ProgramChecking
import Solcore.SourceSemantics.ProgramCheckingSoundness

/-!
# Test: the evaluator on a program checked by the frontend

A source text is checked by the frontend and the evaluator runs it from the empty heap.
`evaluate?` gives the value of the expression that a function returns together with its
derivation of `ExpressionEvaluates`, and `invoke?` gives what a body does on argument values
together with its derivation of `BodyInvokes` or of `BodyFaults`. The `#guard`s compare the
values and the faults, through direct calls, method calls, calls of a function's value and
loops, and say which stop a body with a compound assignment gets.
-/

set_option autoImplicit false

namespace Solcore.Prove.Eval.Test.Frontend

open Solcore.Frontend
open Solcore.Frontend.SourceInference
open Solcore.SourceSemantics
open Solcore.SourceSemantics.Dynamic

def workspace : Workspace.RawWorkspace := {
  entry := "main.solc"
  mainSources := [{
    path := "main.solc"
    content := "pragma solcore;\n" ++ String.intercalate "\n" [
      "function chosen() returns ((word, word)) {",
      "  return 7 < 5 ? (1, 2) : (7 + 5, 0x01);",
      "}",
      "function caller() returns ((word, word)) { return chosen(); }",
      "function ratio(x: word, d: word) returns (word) { unchecked { return x / d; } }",
      "function subject(flag: bool, n: word, d: word) returns (word) {",
      "  let y = ratio(n, d);",
      "  match (flag) {",
      "    case true { if (y < n) { return y; } }",
      "    case false { }",
      "  }",
      "  return n;",
      "}",
      "function assigned(n: word) returns (word) {",
      "  let m : word;",
      "  m = n + 1;",
      "  let k = m;",
      "  k = k + m;",
      "  return k;",
      "}",
      "enum Box<a> { B(a) }",
      "trait Size<a> { function size(x: a) returns (word); }",
      "impl Size<word> { function size(x: word) returns (word) { return x; } }",
      "impl Size<bool> { function size(x: bool) returns (word) { return 1; } }",
      "impl<t> Size<Box<t>> where t: Size {",
      "  function size(x: Box<t>) returns (word) {",
      "    match (x) { case Box.B(inner) { unchecked { return Size.size(inner) + 1; } } }",
      "  }",
      "}",
      "function sized(n: word) returns (word) { return Size.size(n); }",
      "function boxed(n: word) returns (word) { return Size.size(Box.B(Box.B(n))); }",
      "function twice<t>(x: t) returns (word) where t: Size {",
      "  unchecked { return Size.size(x) + Size.size(x); }",
      "}",
      "function throughGeneric(n: word) returns (word) { return twice(Box.B(n)); }",
      "trait Mix<a> { function mix<u>(x: a, y: u) returns (word) where u: Size; }",
      "impl Mix<word> {",
      "  function mix<u>(x: word, y: u) returns (word) where u: Size {",
      "    unchecked { return x + Size.size(y); }",
      "  }",
      "}",
      "function mixed(n: word) returns (word) { return Mix.mix(n, Box.B(true)); }",
      "trait Ratio<a> { function ratio(x: a, d: word) returns (word); }",
      "impl Ratio<word> {",
      "  function ratio(x: word, d: word) returns (word) { unchecked { return x / d; } }",
      "}",
      "impl<t> Ratio<Box<t>> where t: Ratio {",
      "  function ratio(x: Box<t>, d: word) returns (word) {",
      "    match (x) { case Box.B(inner) { return Ratio.ratio(inner, d); } }",
      "  }",
      "}",
      "function divided(n: word, d: word) returns (word) { return Ratio.ratio(Box.B(n), d); }",
      "function throughValue(n: word, d: word) returns (word) { let f = ratio; return f(n, d); }",
      "function summed(n: word) returns (word) {",
      "  let acc = 0;",
      "  for (let i = 0; i < n; i = i + 1) { acc = acc + i; }",
      "  return acc;",
      "}",
      "function counted(n: word) returns (word) {",
      "  let i = 0;",
      "  while (i < n) { i = i + 1; }",
      "  return i;",
      "}",
      "function skipping(n: word) returns (word) {",
      "  let acc = 0;",
      "  for (let i = 0; i < n; i = i + 1) {",
      "    if (i == 3) { break; }",
      "    if (i == 1) { continue; }",
      "    acc = acc + i;",
      "  }",
      "  return acc;",
      "}",
      "function found(n: word) returns (word) {",
      "  for (let i = 0; i < n; i = i + 1) { if (i == 2) { return i; } }",
      "  return n;",
      "}",
      "function dividing(n: word, d: word) returns (word) {",
      "  let acc = 0;",
      "  for (let i = 0; i < n; i = i + 1) { unchecked { acc = acc + n / (d - i); } }",
      "  return acc;",
      "}",
      "function bumped(x: word) returns (word) { x = x + 1; return x; }",
      "function both(a: bool, b: bool) returns (word) {",
      "  match (a, b) { case (true, true) { return 1; } case (_, _) { return 0; } }",
      "}",
      "struct Pair { first: word; second: word; }",
      "function second(p: Pair) returns (word) { return p.second; }",
      "function viaMember(n: word) returns (word) { return second(Pair(1, n)); }",
      "function compound(n: word) returns (word) { n += 1; return n; }",
      "function seven() returns (word) { return 7; }",
      "function throughNone() returns (word) { let f = seven; return f(); }",
      "trait Invoke<self, args, ret> { function invoke(s: self, x: args) returns (ret); }",
      "impl<a, b, r> Invoke<function(a, b) returns (r), (a, b), r> {",
      "  function invoke(s: function(a, b) returns (r), x: (a, b)) returns (r) {",
      "    match (x) { case (p, q) { return s(p, q); } }",
      "  }",
      "}",
      "impl<r> Invoke<function() returns (r), (), r> {",
      "  function invoke(s: function() returns (r), x: ()) returns (r) { return s(); }",
      "}",
      "function invokedNone() returns (word) { return Invoke.invoke(seven, ()); }",
      "function invoked(n: word, d: word) returns (word) {",
      "  return Invoke.invoke(ratio, (n, d));",
      "}"
    ]
  }]
  externalLibraries := []
}

/-- The program that the frontend checks, as the semantics has it. -/
def program? : Option SourceSemantics.Program :=
  match checkProgram workspace with
  | .ok checked => some (Program.ofChecked checked)
  | .error _ => none

/-- The expression of a body's `return`. -/
def returned? (source : TypedSource) : Option ExpressionId :=
  source.nodes.findSome? fun (node : Node) =>
    match node with
    | .statement statement =>
        match statement.form with
        | .returnStmt value => value
        | _ => none
    | .expression _ => none

/-- The heap that the runs start from. -/
def start : Heap := ⟨[], default⟩

/-- The program, and the instance of the body of the function of this name, which has no
type parameter. -/
def instance? (name : String) : Option (SourceSemantics.Program × BodyInstance) := do
  let program ← program?
  let signature ← program.signatures.functions.find? (fun signature => signature.name = name)
  let instantiation : DeclarationInstantiation := {
    declaration := signature.id
    parameterSubstitution := []
    type := signature.scheme.body
    predicates := []
    parameterComptime := signature.parameterComptime
    returnComptime := signature.returnComptime
  }
  let bodyInstance ← functionInstance? program instantiation
  pure (program, bodyInstance)

/-! ## An expression -/

/-- The frame of the body of the function of this name, and the expression that it
returns. -/
def returned (name : String) : Option (Frame × ExpressionId) := do
  let (program, bodyInstance) ← instance? name
  let id ← returned? bodyInstance.source
  pure (bodyFrame program bodyInstance [] [], id)

/-- A frame, an occurrence and an evaluation of it from the empty heap: the value comes with
the derivation that `evalExpression_evaluates` gives for the run. -/
def derivation? (name : String) :
    Option ((frame : Frame) × (id : ExpressionId) × Evaluation frame id start) := do
  let (frame, id) ← returned name
  let evaluation ← evaluate? frame id start
  pure ⟨frame, id, evaluation⟩

def twelveAndOne (value : Value) : Bool :=
  match value with
  | .product (.word left) (.word right) =>
      left == Core.Word.ofNatModulo 12 && right == Core.Word.ofNatModulo 1
  | _ => false

-- `7 < 5 ? (1, 2) : (7 + 5, 0x01)` evaluates to `(12, 1)`.
#guard match derivation? "chosen" with
  | some ⟨_, _, evaluation⟩ => twelveAndOne evaluation.value
  | none => false

/-! ## A body -/

/-- What the body of the function of this name does on these arguments from the empty heap:
the result or the fault comes with the derivation that `invoke?` keeps. -/
def invocation? (name : String) (arguments : List Value) :
    Option ((program : SourceSemantics.Program) × (bodyInstance : BodyInstance) ×
      Invocation program bodyInstance [] arguments start) := do
  let (program, bodyInstance) ← instance? name
  let invocation ← invoke? program bodyInstance [] arguments start
  pure ⟨program, bodyInstance, invocation⟩

def result? (name : String) (arguments : List Value) : Option Value :=
  match invocation? name arguments with
  | some ⟨_, _, .returned result _ _⟩ => some result
  | _ => none

def fault? (name : String) (arguments : List Value) : Option SemanticFault :=
  match invocation? name arguments with
  | some ⟨_, _, .faulted reason _ _⟩ => some reason
  | _ => none

def word (value : Nat) : Value := .word (Core.Word.ofNatModulo value)

def isWord (expected : Nat) (result : Option Value) : Bool :=
  match result with
  | some (.word value) => value == Core.Word.ofNatModulo expected
  | _ => false

-- A direct call: `caller` returns what `chosen` returns.
#guard match result? "caller" [] with
  | some value => twelveAndOne value
  | none => false

-- `subject` through its `let`, its `match` and its `if`: the quotient when `flag` holds
-- and the quotient is below `n`, and `n` otherwise.
#guard isWord 3 (result? "subject" [.bool true, word 12, word 4])
#guard isWord 12 (result? "subject" [.bool true, word 12, word 1])
#guard isWord 12 (result? "subject" [.bool false, word 12, word 4])

-- A `let` without an initializer and two assignments to a local.
#guard isWord 26 (result? "assigned" [word 12])

-- A method of an implementation at `word`; of an implementation with a type parameter and a
-- premise, twice nested; through a generic function's dictionary; and a method with a type
-- parameter and a predicate of its own.
#guard isWord 7 (result? "sized" [word 7])
#guard isWord 9 (result? "boxed" [word 7])
#guard isWord 16 (result? "throughGeneric" [word 7])
#guard isWord 9 (result? "mixed" [word 7])
#guard isWord 3 (result? "divided" [word 12, word 4])

-- A panic inside a method reaches the top through two method calls.
#guard match fault? "divided" [word 12, word 0] with
  | some (.panic code) => code == 0x12
  | _ => false

-- A function as a value, called through a local.
#guard isWord 3 (result? "throughValue" [word 12, word 4])
#guard match fault? "throughValue" [word 12, word 0] with
  | some (.panic code) => code == 0x12
  | _ => false

-- The panic of `/` in `ratio` reaches the top of `subject`.
#guard match fault? "subject" [.bool true, word 12, word 0] with
  | some (.panic code) => code == 0x12
  | _ => false

/-- The stop of the body of the function of this name, if the evaluator refuses its run. -/
def refusal? (name : String) (arguments : List Value) : Option Refusal := do
  let (program, bodyInstance) ← instance? name
  match (invokeBody program bodyInstance [] arguments).outcome start with
  | some (.error (.refused why), _) => some why
  | _ => none

-- A `for` loop with a `let` and an assignment in its header, and a `while` loop.
#guard isWord 10 (result? "summed" [word 5])
#guard isWord 0 (result? "summed" [word 0])
#guard isWord 5 (result? "counted" [word 5])

-- `continue` skips the round of `1` and `break` leaves at `3`; a `return` leaves the loop
-- and the function.
#guard isWord 2 (result? "skipping" [word 9])
#guard isWord 2 (result? "found" [word 9])
#guard isWord 1 (result? "found" [word 1])

-- A panic in the second round of a loop reaches the top.
#guard match fault? "dividing" [word 3, word 1] with
  | some (.panic code) => code == 0x12
  | _ => false

-- An assignment to a parameter, a `match` on a tuple with tuple patterns, and a field.
#guard isWord 6 (result? "bumped" [word 5])
#guard isWord 1 (result? "both" [.bool true, .bool true])
#guard isWord 0 (result? "both" [.bool true, .bool false])
#guard isWord 5 (result? "viaMember" [word 5])

-- A function's value called with no argument; and methods at a function type that call the
-- value: with no argument, and with the parts of a pair through a `match` on it.
#guard isWord 7 (result? "throughNone" [])
#guard isWord 7 (result? "invokedNone" [])
#guard isWord 3 (result? "invoked" [word 12, word 4])
#guard match fault? "invoked" [word 12, word 0] with
  | some (.panic code) => code == 0x12
  | _ => false

#guard match refusal? "compound" [word 2] with
  | some (.notCovered what) => what == "compound assignment"
  | _ => false

end Solcore.Prove.Eval.Test.Frontend
