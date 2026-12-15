use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
};

use hir::{Db as HirDb, diag::Diagnostic};
use hull::evm::EvmTarget;

mod asm;
mod location;
mod lower;
mod names;
mod validate;

use location::Location;
pub use lower::{
    render_hull_program, render_hull_program_object, render_hull_program_object_for,
    render_hull_program_returning_runtime_entry, translate_hull_program,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TranslationError(Box<Diagnostic>);

impl TranslationError {
    fn new(message: impl Into<String>) -> Self {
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

struct Translator<'db> {
    target: EvmTarget,
    db: &'db dyn HirDb,
    counter: usize,
    name_counter: usize,
    used_yul_names: BTreeSet<String>,
    vars: Vec<BTreeMap<String, Location>>,
    user_functions: BTreeSet<String>,
}

impl<'db> Translator<'db> {
    fn new(db: &'db dyn HirDb, target: EvmTarget) -> Self {
        Self {
            db,
            target,
            counter: 0,
            name_counter: 0,
            used_yul_names: BTreeSet::new(),
            vars: vec![BTreeMap::new()],
            user_functions: BTreeSet::new(),
        }
    }
}
