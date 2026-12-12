import Lean.LabelAttribute

/-! The label of the entry codecs `solcore_entry` chooses from (`Entry/Command`). A codec is
tagged by its `wire` theorem,

`Composes p (D.body p) D.evidence [args, rets] fn vs s (enc p)`:

`callBytes sel ws` decodes as the values `vs`, the callback `fn` runs on them and `enc` writes its
result. Its explicit parameters are, in order, the extension, `fn`, `args`, `rets`, `s`, `sel`, the
wire words, the `wire` equation and any premise on the words (an address's `AddressClean`). -/

register_label_attr solcore_entry_codec
