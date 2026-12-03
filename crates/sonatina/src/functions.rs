//! The functions of a compiled program, as the source declares them.
//!
//! Lowering makes one IR function for each Hull function, one for each inline
//! Yul function, and one entry function for each section. The byte map names an
//! IR function by its symbol ([`crate::PcDebug::func`]); this table says what the
//! source calls it.

use hull::origin::ResolvedOrigin;

/// How control reaches a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionKind {
    /// By an internal call: the code starts with a `JUMPDEST` that the caller's
    /// `JUMP` lands on, and it ends in a `JUMP` back to the caller.
    Called,
    /// By the EVM, as the start of a section. Nothing called it and it does not
    /// return.
    SectionEntry,
}

/// One function of a compiled program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionInfo {
    /// The name of the IR function: the `func` of every range of its code.
    pub symbol: String,
    pub kind: FunctionKind,
    /// The name that the source gives the function, not the name of its
    /// specialization. A function that the compiler made and the source does not
    /// name has the compiler's name for it. `None` for a function that the source
    /// does not name and the compiler did not make, such as a lifted lambda. The
    /// entry function of a section has the name of the section.
    pub identifier: Option<String>,
    /// The definition of the function: its file and range, and the reason when
    /// the compiler made the function. `None` when the definition has no range,
    /// and for a helper that the compiler made for no source text.
    pub definition: Option<ResolvedOrigin>,
    /// The index of the IR block that the function is entered at. Lowering does
    /// not know it; it is filled in from the module that is compiled, and is
    /// `None` before that.
    pub entry_block: Option<u32>,
}
