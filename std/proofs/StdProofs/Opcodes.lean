import StdProofs.Opcodes.Pure
import StdProofs.Opcodes.Storage
import StdProofs.Opcodes.Memory
import StdProofs.Opcodes.Env

/-! The laws of `std.opcodes`' wrappers, in `Opcodes/`: `Pure` (word functions), `Storage`, `Memory`
(writes, copies, hashes, logs, `revert_`), `Env` (the state's readers and the halts); `Compare`
(`lt`, `xor`) and `Calls` (calls, creates, `gas`, `selfdestruct`) are imported by `OpcodesMore` and
`Outside`. This module and those keep their names importable. -/
