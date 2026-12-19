import Solcore.Frontend.Prepared
import Solcore.Syntax.Parser
import Lean.Elab.Command

/-!
# Dispatch name types against the module's written types

A contract's public method reserves its dispatch name type's name (`DispatchNameTy_C_f`) in the
whole module, as the compiler reserves it: a type, alias, trait or contract of that name collides,
in the module or in any of its contracts. The collision is reported at the written name.
-/

namespace Solcore.Test.Frontend.Prepared.DispatchNames

open Lean Elab Command Solcore Solcore.Frontend Solcore.Syntax

private def prepared (text : String) : Except String (Except Frontend.Prepared.Error Frontend.Prepared.Module) := do
  let out ← (Parser.parse ⟨⟨.main, "main.sol"⟩, text⟩).mapError reprStr
  unless out.isDiagnosticFree do throw "parse diagnostics"
  let some id := workspaceModuleOfSyntaxSource? out.parsed.source | throw "module id"
  return Frontend.Prepared.prepareModule ⟨id, out.parsed⟩

/-- The written name's first byte in `text`. -/
private def written (text name : String) : Nat :=
  (text.splitOn name).head!.utf8ByteSize

private def collides (text name : String) : Except String Unit := do
  match ← prepared text with
  | .error (.duplicateGeneratedType "DispatchNameTy_C_f" _ span) =>
    unless span.startByte == written text name do
      throw s!"{name}: reported at byte {span.startByte}, written at {written text name}"
  | .error e => throw s!"{name}: {reprStr e}"
  | .ok _ => throw s!"{name}: not refused"

private def head := "pragma solcore; contract C { "

private def check : Except String Unit := do
  collides "pragma solcore; enum DispatchNameTy_C_f { X } contract C { function f() public {} }"
    "DispatchNameTy_C_f { X }"
  collides (head ++ "enum DispatchNameTy_C_f { X } function f() public {} }") "DispatchNameTy_C_f { X }"
  collides (head ++ "type DispatchNameTy_C_f = word; function f() public {} }") "DispatchNameTy_C_f ="
  collides ("pragma solcore; contract D { enum DispatchNameTy_C_f { X } } " ++
    "contract C { function f() public {} }") "DispatchNameTy_C_f { X }"
  -- A name that is not reserved, and a function of a reserved name: the name is a type's.
  let .ok (.ok _) := prepared (head ++ "enum DispatchNameTy_C_g { X } function f() public {} }")
    | throw "an unreserved name was refused"
  let .ok (.ok _) := prepared ("pragma solcore; function DispatchNameTy_C_f() {} " ++
      "contract C { function f() public {} }")
    | throw "a function of a reserved name was refused"

run_cmd do
  if let .error e := check then throwError e

end Solcore.Test.Frontend.Prepared.DispatchNames
