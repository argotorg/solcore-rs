//! EVM bytecode generation for lowered Sonatina modules.

use std::{error::Error, fmt, str::FromStr};

use hir::Db as HirDb;
use hull::Program as HullProgram;
use sonatina_codegen::{EvmCompile, OptLevel, RunsTarget};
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

/// A Sonatina optimization level, spelled as `sonatina build -O` spells it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvmOptLevel {
    O0,
    O1,
    Os,
    O2,
}

impl EvmOptLevel {
    fn codegen(self) -> OptLevel {
        match self {
            Self::O0 => OptLevel::O0,
            Self::O1 => OptLevel::O1,
            Self::Os => OptLevel::Os,
            Self::O2 => OptLevel::O2,
        }
    }
}

impl FromStr for EvmOptLevel {
    type Err = String;

    /// Accepts `0`, `1`, `2` and `s`, each optionally written with a leading
    /// `O`.
    fn from_str(level: &str) -> Result<Self, String> {
        match level.strip_prefix('O').unwrap_or(level) {
            "0" => Ok(Self::O0),
            "1" => Ok(Self::O1),
            "s" => Ok(Self::Os),
            "2" => Ok(Self::O2),
            _ => Err("supported build optimization levels are 0, 1, 2, and s".to_owned()),
        }
    }
}

/// Code generation settings, with the same meaning as the options of
/// `sonatina build`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EvmCodegenOptions {
    /// Optimization level. When absent, the level is `-O 0`, or `-O 2` when
    /// `optimize_runs` is set.
    pub opt_level: Option<EvmOptLevel>,
    /// Expected number of executions of the deployed runtime code. Sonatina
    /// trades code size against run-time gas for this value.
    pub optimize_runs: Option<u64>,
}

impl EvmCodegenOptions {
    /// Returns the effective optimization level, or the reason the settings
    /// cannot be combined. Expected runs have no effect on unoptimized code
    /// and are meaningless for size-only optimization, so they are refused
    /// with `-O 0` and `-O s`.
    pub fn resolve_opt_level(&self) -> Result<EvmOptLevel, String> {
        match (self.opt_level, self.optimize_runs) {
            (Some(EvmOptLevel::O0), Some(_)) => {
                Err("--optimize-runs cannot be used with -O 0".to_owned())
            }
            (Some(EvmOptLevel::Os), Some(_)) => Err(
                "--optimize-runs cannot be used with -O s; use --optimize-runs 0 to minimize deploy size"
                    .to_owned(),
            ),
            (Some(level), _) => Ok(level),
            (None, Some(_)) => Ok(EvmOptLevel::O2),
            (None, None) => Ok(EvmOptLevel::O0),
        }
    }
}

/// A failure while translating Hull or generating EVM bytecode from it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvmCompileError {
    Translation(TranslationError),
    Options(String),
    Codegen(String),
}

impl fmt::Display for EvmCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Translation(error) => write!(f, "Sonatina translation failed: {error}"),
            Self::Options(message) => f.write_str(message),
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
/// With default options the module is compiled unoptimized (`-O 0`), which
/// is also the Sonatina default.
pub fn compile_module_to_evm(
    module: Module,
    options: &EvmCodegenOptions,
) -> Result<Vec<EvmObject>, EvmCompileError> {
    let opt_level = options
        .resolve_opt_level()
        .map_err(EvmCompileError::Options)?;
    let artifacts = EvmCompile::new(module)
        .with_opt_level(opt_level.codegen())
        .with_optimize_runs(options.optimize_runs.map(RunsTarget::Finite))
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
    options: &EvmCodegenOptions,
) -> Result<Vec<EvmObject>, EvmCompileError> {
    compile_module_to_evm(translate_hull_program(db, program)?, options)
}
