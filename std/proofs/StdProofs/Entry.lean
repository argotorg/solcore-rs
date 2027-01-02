import StdProofs.Entry.Prepare
import StdProofs.Entry.Codec
import StdProofs.Entry.Rejects
import StdProofs.Entry.Cases

/-! `solcore_prepare_entry C as L`: the certified runtime of the loaded contract `C`
(`Entry/Prepare`) and each row's ABI codec built from its dictionary (`Entry/Codec`).
`L.CallLeaves` relates the entry state to the storage a call leaves. `L.OneCall` and `L.Calls`
relate storage before and after one call or any number of calls (`Entry/Calls`). -/
