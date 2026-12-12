import Solcore.Prove.Load.Test.Std
import Solcore.Prove.Tactic

/-! The generic frame forms over the pinned std fixture (`Load/Test/Std.lean`): a function's frame and a
method's frame, named by the library's namespace. -/

namespace Solcore.Prove.Tactic.Test.Frame
open SourceSemantics Determinism

solcore_prepare Sol.Std.opcodes.add.definition as Add
solcore_prepare Sol.Std.std.«impl#StorageType<word>».store.definition as Write

local instance : FormAdmission := .withFaults

example : FrameAdmitted Sol.Std.program (Add.body Sol.Std.program).context
    (Add.body Sol.Std.program).source :=
  solcore_function_frame Sol.Std Add

example : FrameAdmitted Sol.Std.program (Write.body Sol.Std.program).context
    (Write.body Sol.Std.program).source :=
  solcore_method_frame Sol.Std Sol.Std.std.«impl#StorageType<word>».store

/-- error: Sol.Std.opcodes.add.signature is no impl method's signature of library Sol.Std -/
#guard_msgs in
example : FrameAdmitted Sol.Std.program (Add.body Sol.Std.program).context
    (Add.body Sol.Std.program).source :=
  solcore_method_frame Sol.Std Sol.Std.opcodes.add

/-- error: there is no constant Sol.Std.std.«impl#StorageType<word>».stor.signature -/
#guard_msgs in
example : FrameAdmitted Sol.Std.program (Write.body Sol.Std.program).context
    (Write.body Sol.Std.program).source :=
  solcore_method_frame Sol.Std Sol.Std.std.«impl#StorageType<word>».stor

example : (Sol.Std.own.methods)[solcore_position% Sol.Std.std.«impl#StorageType<word>».store.definition]? =
    some Sol.Std.std.«impl#StorageType<word>».store.definition :=
  solcore_own_at% Sol.Std.own.methods Sol.Std.std.«impl#StorageType<word>».store.definition

end Solcore.Prove.Tactic.Test.Frame
