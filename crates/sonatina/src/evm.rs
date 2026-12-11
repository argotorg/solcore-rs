//! EVM bytecode generation for lowered Sonatina modules.

use std::{error::Error, fmt};

use hir::Db as HirDb;
use hull::Program as HullProgram;
use sonatina_codegen::{EvmCompile, OptLevel};
use sonatina_ir::Module;

use crate::{TranslationError, translate_hull_program};

/// Creation and runtime code for one compiled object.
///
/// A section the module does not define is empty. An object-less program
/// compiles to one object whose `init` section is not a constructor, so
/// callers should execute its `runtime` section directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvmObject {
    pub name: String,
    pub init: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// A failure while translating Hull or generating EVM bytecode from it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvmCompileError {
    Translation(TranslationError),
    Codegen(String),
}

impl fmt::Display for EvmCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Translation(error) => write!(f, "Sonatina translation failed: {error}"),
            Self::Codegen(message) => write!(f, "EVM bytecode generation failed: {message}"),
        }
    }
}

impl Error for EvmCompileError {}

impl From<TranslationError> for EvmCompileError {
    fn from(error: TranslationError) -> Self {
        Self::Translation(error)
    }
}

/// Generates EVM bytecode for every object of a lowered module.
///
/// Without `optimize_runs` the module is compiled unoptimized (`-O 0`), which
/// is also the Sonatina default. With `optimize_runs` the module is compiled
/// at the full optimization level and Sonatina trades code size against
/// run-time gas for that many expected executions of the runtime code, as
/// `sonatina build --optimize-runs` does.
pub fn compile_module_to_evm(
    module: Module,
    optimize_runs: Option<u64>,
) -> Result<Vec<EvmObject>, EvmCompileError> {
    let opt_level = match optimize_runs {
        None => OptLevel::O0,
        Some(_) => OptLevel::O2,
    };
    let artifacts = EvmCompile::new(module)
        .with_opt_level(opt_level)
        .with_optimize_runs(optimize_runs)
        .compile()
        .map_err(|errors| EvmCompileError::Codegen(format!("{errors:?}")))?;
    Ok(artifacts
        .into_iter()
        .map(|artifact| {
            let mut object = EvmObject {
                name: artifact.object.0.to_string(),
                init: Vec::new(),
                runtime: Vec::new(),
            };
            for (name, section) in artifact.sections {
                match name.0.as_str() {
                    "init" => object.init = section.bytes,
                    "runtime" => object.runtime = section.bytes,
                    _ => {}
                }
            }
            object
        })
        .collect())
}

/// Lowers a checked Hull program and generates EVM bytecode for it.
pub fn compile_hull_program_to_evm<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
    optimize_runs: Option<u64>,
) -> Result<Vec<EvmObject>, EvmCompileError> {
    compile_module_to_evm(translate_hull_program(db, program)?, optimize_runs)
}
