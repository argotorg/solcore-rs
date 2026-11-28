import Solcore.Syntax.Parser
import Solcore.Syntax.Parser.Internal.StructProofs
import Solcore.Syntax.Parser.Internal.Completeness

/-!
# Struct syntax tests

A struct declaration at top level and in a contract, as the one-constructor enum it stands for
(`Syntax.structDeclOf`): its name, generics, fields and spans, a derive before it, recovery at a
`struct` boundary, and the theorems' external consumers.
-/

set_option autoImplicit false

namespace Tests

open Solcore.Syntax
open Solcore.Syntax.Parser

/-! External consumers for the struct declaration's grammar, parser and proofs. -/

example := @structDecl_validFor
example := @structDecl_none_validFor
example := @structDecl_preservesTokenWindow
example := @structDecl_cursorMonotoneOnSuccess
example := @structDecl_none_startsAtCurrentTokenOnSuccess
example := @structDecl_some_preservesDerivedStartOnSuccess
example := @structDecl_cursor_lt_onSuccess
example := @structDecl_invariantFreeOnValid
example := @structDecl_ne_invariant
example := @structDecl_reflectsDiagnosticFreeOnSuccess
example := @structDecl_success_sound
example := @structDecl_success_sound_and_validFor
example := @structDecl_none_success_sound_and_validFor
example := @structDecl_ordinaryOutcome_sound
example := @structDecl_exactOutcomeSpec
example := @structDecl_success_result_unique
example := @structDecl_reject_output_unique
example := @structDecl_ordinary_success_iff
example := @structDecl_ordinary_reject_iff
example := @StructInternals.structField_elementTotalityContract
example := @StructInternals.structBody_exactOutcomeSpec
example := @StructInternals.structBody_success_sound_and_validFor
example := @DeclarativeGrammar.StructDeclParses.withDerive

private abbrev ByteRange := Nat × Nat

private def structSource : SourceId := {
  origin := .main
  path := "parser-structs.sol"
}

private def assertEqual {alpha : Type} [BEq alpha] [Repr alpha]
    (actual expected : alpha) (label : String) : IO Unit := do
  unless actual == expected do
    throw (IO.userError
      s!"{label}: expected {reprStr expected}, got {reprStr actual}")

private def byteRange (span : SourceSpan) : ByteRange :=
  (span.startByte, span.endByte)

private def checkedParse (label content : String) : IO ParseOutput := do
  let file : SourceFile := { id := structSource, content }
  match Parser.parse file with
  | .error error => throw (IO.userError
      s!"{label}: parser invariant failed: {reprStr error}")
  | .ok output =>
      assertEqual output.lexicalDiagnostics [] s!"{label} lexical diagnostics"
      unless output.parsed.items.all (fun item => item.span.isValidFor file) do
        throw (IO.userError s!"{label}: invalid item span")
      unless output.parseDiagnostics.all
          (fun diagnostic => diagnostic.span.isValidFor file) do
        throw (IO.userError s!"{label}: invalid diagnostic span")
      pure output

private def qualifiedText (name : QualifiedName) : String :=
  String.intercalate "."
    (name.value.components.toList.map (fun item => item.value))

private def typeName? (type : TypeExpr) : Option String :=
  match type.value with
  | .named name none => some (qualifiedText name)
  | _ => none

private def genericNames (parameters : GenericParameters) : List String :=
  parameters.elements.toList.map (fun name => name.value)

/-- A struct's one constructor: its name, span, field types and field names. -/
private def constructorShape (constructor : EnumConstructor) :
    String × ByteRange × Option (ByteRange × List (Option String)) ×
      Option (List (String × ByteRange)) :=
  (constructor.value.name.value, byteRange constructor.span,
    constructor.value.fields.map (fun fields =>
      (byteRange fields.span, fields.elements.map typeName?)),
    constructor.value.fieldNames.map (fun names =>
      names.map (fun name => (name.value, byteRange name.span))))

private def testTopLevelStruct : IO Unit := do
  let output ← checkedParse "top-level struct" "struct Pair<a, b> { first: a; second: b; }"
  assertEqual output.parseDiagnostics [] "top-level struct diagnostics"
  match output.parsed.items with
  | [{ value := .enum declaration, span, .. }] =>
      assertEqual (byteRange span) (0, 42) "struct item span"
      assertEqual (byteRange declaration.span) (0, 42) "struct span"
      assertEqual declaration.value.name.value "Pair" "struct name"
      assertEqual (declaration.value.parameters.map genericNames) (some ["a", "b"])
        "struct generics"
      assertEqual (byteRange declaration.value.bodySpan) (18, 42) "struct body span"
      assertEqual (declaration.value.deriveAttribute.isSome) false "struct derive"
      assertEqual (declaration.value.constructors.map constructorShape)
        [("Pair", (7, 42), some ((18, 42), [some "a", some "b"]),
          some [("first", (20, 25)), ("second", (30, 36))])] "struct constructor"
  | items => throw (IO.userError s!"top-level struct items changed: {reprStr items}")

private def testEmptyAndRepeatedFields : IO Unit := do
  let empty ← checkedParse "empty struct" "struct Unit {}"
  assertEqual empty.parseDiagnostics [] "empty struct diagnostics"
  match empty.parsed.items with
  | [{ value := .enum declaration, .. }] =>
      assertEqual (byteRange declaration.span) (0, 14) "empty struct span"
      assertEqual (declaration.value.constructors.map constructorShape)
        [("Unit", (7, 14), some ((12, 14), []), some [])] "empty struct constructor"
  | items => throw (IO.userError s!"empty struct items changed: {reprStr items}")
  -- A repeated field parses; the program's formation refuses it.
  let repeated ← checkedParse "repeated struct field" "struct D { x: word; x: word; }"
  assertEqual repeated.parseDiagnostics [] "repeated field diagnostics"
  match repeated.parsed.items with
  | [{ value := .enum declaration, .. }] =>
      assertEqual (declaration.value.constructors.map fun constructor =>
        constructor.value.fieldNames.map (·.map (·.value)))
        [some ["x", "x"]] "repeated field names"
  | items => throw (IO.userError s!"repeated field items changed: {reprStr items}")

private def testDerivedStruct : IO Unit := do
  let output ← checkedParse "derived struct" "#[derive(Eq)] struct Point { x: word; y: word; }"
  assertEqual output.parseDiagnostics [] "derived struct diagnostics"
  match output.parsed.items with
  | [{ value := .enum declaration, span, .. }] =>
      assertEqual (byteRange span) (0, 48) "derived struct item span"
      assertEqual (byteRange declaration.span) (0, 48) "derived struct span"
      assertEqual (declaration.value.deriveAttribute.map fun derive =>
        derive.value.targets.elements.map qualifiedText) (some ["Eq"])
        "derived struct targets"
      assertEqual (declaration.value.constructors.map constructorShape)
        [("Point", (21, 48), some ((27, 48), [some "word", some "word"]),
          some [("x", (29, 30)), ("y", (38, 39))])] "derived struct constructor"
  | items => throw (IO.userError s!"derived struct items changed: {reprStr items}")

private def testContractStructs : IO Unit := do
  let output ← checkedParse "contract structs"
    "contract C { #[derive(Eq)] struct Local { v: word; } struct Other {} }"
  assertEqual output.parseDiagnostics [] "contract struct diagnostics"
  match output.parsed.items with
  | [{ value := .contract contract, .. }] =>
      match contract.value.members with
      | [localMember, otherMember] =>
          assertEqual [byteRange localMember.span, byteRange otherMember.span] [(13, 52), (53, 68)]
            "contract struct spans"
          match localMember.value, otherMember.value with
          | .enum localDecl, .enum otherDecl =>
              assertEqual (localDecl.value.deriveAttribute.map fun derive =>
                derive.value.targets.elements.map qualifiedText) (some ["Eq"])
                "contract struct derive"
              assertEqual (localDecl.value.constructors.map constructorShape)
                [("Local", (34, 52), some ((40, 52), [some "word"]),
                  some [("v", (42, 43))])] "contract struct constructor"
              assertEqual (otherDecl.value.constructors.map constructorShape)
                [("Other", (60, 68), some ((66, 68), []), some [])]
                "contract empty struct constructor"
          | localValue, otherValue => throw (IO.userError
              s!"contract struct members changed: {reprStr localValue} {reprStr otherValue}")
      | members => throw (IO.userError s!"contract struct members changed: {reprStr members}")
  | items => throw (IO.userError s!"contract struct items changed: {reprStr items}")
  -- A field named `struct` stays a field: the field guard comes first.
  let field ← checkedParse "contract field named struct" "contract C { struct: word; }"
  assertEqual field.parseDiagnostics [] "struct-named field diagnostics"
  match field.parsed.items with
  | [{ value := .contract contract, .. }] =>
      match contract.value.members with
      | [{ value := .field declaration, .. }] =>
          assertEqual declaration.value.name.value "struct" "struct-named field"
      | members => throw (IO.userError s!"struct-named field changed: {reprStr members}")
  | items => throw (IO.userError s!"struct-named field items changed: {reprStr items}")

private def diagnosticShapes (output : ParseOutput) :
    List (ByteRange × ParseDiagnosticKind) :=
  output.parseDiagnostics.map fun diagnostic => (byteRange diagnostic.span, diagnostic.kind)

/-- A struct rejects at its first missing token, and `struct` stops the recovery of unrecognized
input and of an import's missing semicolon, at top level and in a contract. -/
private def testStructRejectionAndRecovery : IO Unit := do
  -- A declaration that rejects at a recognized start fails the file.
  let missing ← checkedParse "struct missing semicolon" "struct P { x: word }"
  assertEqual (diagnosticShapes missing)
    [((19, 20), .unexpected (some (.symbol .rightBrace))
      { head := .symbol .semicolon, tail := [] } .topItem)] "missing semicolon diagnostic"
  assertEqual missing.parsed.items.length 0 "missing semicolon items"
  let topLevel ← checkedParse "top-level recovery before struct"
    "foo bar struct S { x: word; }"
  assertEqual (diagnosticShapes topLevel) [((0, 7), .recovered .topItem)]
    "top-level recovery diagnostic"
  match topLevel.parsed.items with
  | [{ value := .error, span := errorSpan, .. }, { value := .enum declaration, .. }] =>
      assertEqual (byteRange errorSpan) (0, 7) "recovered top item span"
      assertEqual (byteRange declaration.span) (8, 29) "struct after recovery"
  | items => throw (IO.userError s!"top-level recovery items changed: {reprStr items}")
  let member ← checkedParse "contract recovery before struct"
    "contract C { foo bar struct S { x: word; } }"
  assertEqual (diagnosticShapes member) [((13, 20), .recovered .contractMember)]
    "contract recovery diagnostic"
  match member.parsed.items with
  | [{ value := .contract contract, .. }] =>
      match contract.value.members with
      | [{ value := .error, span := errorSpan, .. }, { value := .enum declaration, .. }] =>
          assertEqual (byteRange errorSpan) (13, 20) "recovered member span"
          assertEqual (byteRange declaration.span) (21, 42) "contract struct after recovery"
      | members => throw (IO.userError s!"contract recovery members changed: {reprStr members}")
  | items => throw (IO.userError s!"contract recovery items changed: {reprStr items}")
  let imported ← checkedParse "import terminator before struct" "import a struct S {}"
  assertEqual (diagnosticShapes imported)
    [((9, 15), .constraintViolation (.trailingSemicolonRequired .importDecl))]
    "import terminator diagnostic"
  match imported.parsed.items with
  | [{ value := .importDecl _, .. }, { value := .enum declaration, .. }] =>
      assertEqual (byteRange declaration.span) (9, 20) "struct after an import"
  | items => throw (IO.userError s!"import terminator items changed: {reprStr items}")

/-- Run the struct declaration's parser regressions. -/
def testSyntaxParserStructs : IO Unit := do
  testTopLevelStruct
  testEmptyAndRepeatedFields
  testDerivedStruct
  testContractStructs
  testStructRejectionAndRecovery

end Tests
