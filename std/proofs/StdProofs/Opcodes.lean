import StdProofs.Opcodes.Pure
import StdProofs.Opcodes.Storage
import StdProofs.Opcodes.Memory
import StdProofs.Opcodes.Env

/-! The laws of `std.opcodes`' wrappers, in `Opcodes/`: `Pure` (word functions), `Storage`, `Memory`
(writes, copies, hashes, logs, `revert_`), `Env` (the state's readers and the halts); `Calls`
(calls, creates, `gas`, `selfdestruct`) is imported by `Outside`. This module, `OpcodesMore` and
`Opcodes/Compare` keep their names importable. -/
