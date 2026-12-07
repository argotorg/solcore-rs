//! `--ethdebug`: stock ethdebug files for the contracts of a program.

use ethdebug::{Compilation, Environment, Source};
use hir::keccak::keccak256;
use hull::origin::SourceCatalog;
use sonatina::{
    CompiledObject, OptLevel,
    debug::{self, Missing, Resources},
};

use crate::{
    db::DriverDb,
    emit::{hex, opt_level_name},
};

const COMPILER_VERSION: &str = env!("CARGO_PKG_VERSION");

/// The name and text of every file `--ethdebug` writes besides the bytecode.
///
/// Source ranges come from the byte maps of `objects`, which must have been
/// compiled with debug info. Compiler-generated code gets a `code` context
/// pointing to a synthetic source under `solcore:generated/`; bytes without an
/// origin get no context.
pub(crate) fn ethdebug_files(
    db: &DriverDb,
    catalog: &SourceCatalog<'_>,
    program: &hull::Program<'_>,
    objects: &[CompiledObject],
    opt_level: OptLevel,
) -> Result<Vec<(String, String)>, String> {
    let table = catalog.table();
    let mut sources = debug::sources(db, catalog)?;
    // The id names the inputs of the compiler. The synthetic generated sources are
    // made by the compiler, from the same inputs, so they are not part of it.
    let id = compilation_id(opt_level, &sources);
    debug::append_generated_sources(table, objects, &mut sources)?;
    let compilation = compilation(&id, &sources);

    // The programs name their types by id, so they are written first and the
    // resources document last, from the table they filled.
    let mut resources = Resources::new();
    let explain = std::env::var_os(EXPLAIN_VARIABLE).is_some();
    if explain {
        resources.explain();
    }
    let mut programs = Vec::new();
    for object in objects {
        let environments = [
            Some(Environment::Create),
            object.runtime.is_some().then_some(Environment::Call),
        ];
        for environment in environments.into_iter().flatten() {
            let json = debug::program_json(
                db,
                table,
                program,
                object,
                environment,
                &compilation,
                Some(&mut resources),
            )?;
            programs.push(json_file(
                program_filename(&object.contract, environment),
                &json,
            )?);
        }
    }
    let mut out = vec![
        json_file(
            "ethdebug_resources.json".to_owned(),
            &resources.json(&compilation),
        )?,
        json_file(
            "ethdebug_compilation.json".to_owned(),
            &ethdebug::compilation_json(&compilation),
        )?,
    ];
    out.extend(programs);
    if explain {
        out.push(json_file(
            MISSING_FILENAME.to_owned(),
            &missing_json(resources.missing()),
        )?);
    }
    Ok(out)
}

/// When this environment variable is set, `--ethdebug` also writes
/// [`MISSING_FILENAME`]. It is an aid for the tests that measure where the
/// stack pointers of parameters and locals are missing, and not part of the
/// debug output.
const EXPLAIN_VARIABLE: &str = "SOLCORE_ETHDEBUG_EXPLAIN_MISSING";
const MISSING_FILENAME: &str = "ethdebug_missing_pointers.json";

/// The records of `missing` as a table of reasons and a list of
/// `[contract, pc, binding, reason]` rows, with the binding and the reason as
/// indexes into their tables (`-1` when the opcode lists no binding).
fn missing_json(missing: &[Missing]) -> serde_json::Value {
    let mut reasons: Vec<&str> = Vec::new();
    let mut bindings: Vec<serde_json::Value> = Vec::new();
    let mut rows = Vec::new();
    for record in missing {
        let reason = reasons
            .iter()
            .position(|reason| *reason == record.reason)
            .unwrap_or_else(|| {
                reasons.push(record.reason);
                reasons.len() - 1
            });
        let binding = record.binding.as_ref().map_or(-1, |binding| {
            let value = serde_json::json!({
                "identifier": binding.identifier,
                "declaration": binding.declaration,
            });
            bindings
                .iter()
                .position(|seen| *seen == value)
                .unwrap_or_else(|| {
                    bindings.push(value);
                    bindings.len() - 1
                }) as i64
        });
        rows.push(serde_json::json!([
            record.contract,
            record.pc,
            binding,
            reason
        ]));
    }
    serde_json::json!({ "reasons": reasons, "bindings": bindings, "rows": rows })
}

pub(crate) fn program_filename(contract: &str, environment: Environment) -> String {
    let suffix = match environment {
        Environment::Create => "_ethdebug.json",
        Environment::Call => "_ethdebug-runtime.json",
    };
    format!("{contract}{suffix}")
}

fn compilation<'a>(id: &'a str, sources: &'a [Source<'a>]) -> Compilation<'a> {
    Compilation {
        id,
        compiler_name: "solcore",
        compiler_version: COMPILER_VERSION,
        sources,
    }
}

fn json_file(name: String, json: &serde_json::Value) -> Result<(String, String), String> {
    let mut text = serde_json::to_string_pretty(json)
        .map_err(|err| format!("failed to render `{name}`: {err}"))?;
    text.push('\n');
    Ok((name, text))
}

/// The compilation id: `solcore-` and the keccak hash of the compiler version, the
/// optimization level and the path and text of each source, each length-prefixed.
/// `sources` are the files that the compiler was given, without the synthetic
/// generated sources, so that the id depends on the inputs alone.
fn compilation_id(opt_level: OptLevel, sources: &[Source<'_>]) -> String {
    let mut data = Vec::new();
    let mut field = |text: &str| {
        data.extend((text.len() as u64).to_be_bytes());
        data.extend(text.as_bytes());
    };
    field(COMPILER_VERSION);
    field(opt_level_name(opt_level));
    for source in sources {
        field(source.path);
        field(source.contents);
    }
    format!("solcore-{}", hex(&keccak256(&data)))
}
