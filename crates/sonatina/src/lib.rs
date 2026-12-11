//! Checked Hull-to-Sonatina lowering for EVM targets (Osaka by default).

mod lower;

use std::{error::Error, fmt};

use hir::{Db as HirDb, diag::Diagnostic};
use hull::{Program as HullProgram, evm::EvmTarget};
use sonatina_ir::{Module, ir_writer::ModuleWriter};
pub use sonatina_triple::EvmVersion;

/// A failure while translating typed Hull into Sonatina IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TranslationError(Box<Diagnostic>);

impl TranslationError {
    pub(crate) fn new(message: impl Into<String>) -> Self {
        Self(Box::new(Diagnostic::error(message)))
    }

    fn from_diagnostic(diagnostic: Diagnostic) -> Self {
        Self(Box::new(diagnostic))
    }

    pub fn message(&self) -> &str {
        &self.0.message
    }

    pub fn into_diagnostic(self) -> Diagnostic {
        *self.0
    }
}

impl fmt::Display for TranslationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

impl Error for TranslationError {}

/// Lowers a checked Hull program to verified Sonatina IR.
pub fn translate_hull_program<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
) -> Result<Module, TranslationError> {
    translate_hull_program_for(db, program, EvmVersion::Osaka)
}

/// Lowers a checked Hull program to verified Sonatina IR for the given EVM
/// target. Passing a fork version selects its default proposals.
pub fn translate_hull_program_for<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
    target: impl Into<EvmTarget>,
) -> Result<Module, TranslationError> {
    lower::translate_hull_program(db, program, target.into())
}

/// Lowers a single-contract program with a wrapper that calls the named runtime
/// entry and returns its scalar result as 32 bytes of EVM return data.
///
/// The wrapper follows the runtime object's own statements. Callers that want
/// only the named function to run should clear those statements first.
pub fn translate_hull_program_returning_runtime_entry<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
    entry: &str,
) -> Result<Module, TranslationError> {
    lower::translate_hull_program_returning_runtime_entry(db, program, entry)
}

/// Lowers and prints a checked Hull program as textual Sonatina IR.
pub fn render_hull_program<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
) -> Result<String, TranslationError> {
    render_hull_program_for(db, program, EvmVersion::Osaka)
}

/// Lowers and prints a checked Hull program as textual Sonatina IR for the
/// given EVM target. Passing a fork version selects its default proposals.
pub fn render_hull_program_for<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
    target: impl Into<EvmTarget>,
) -> Result<String, TranslationError> {
    let module = translate_hull_program_for(db, program, target)?;
    Ok(ModuleWriter::new(&module).dump_string())
}
