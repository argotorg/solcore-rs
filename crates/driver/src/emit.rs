use std::{
    fs,
    path::{Path, PathBuf},
};

use hir::{diag::Diagnostic, input::SourceFile};
use nameres::ModuleId;

use crate::{
    args::{Args, EmitTarget},
    db::DriverDb,
};

#[derive(Debug)]
pub(crate) enum BackendFailure {
    Diagnostics(Vec<Diagnostic>),
    Message(String),
}

pub(crate) fn maybe_emit_abi_outputs(
    db: &DriverDb,
    entry: ModuleId<'_>,
    args: &Args,
) -> Result<(), String> {
    if !args.emit_abi {
        return Ok(());
    }

    let outputs = compiler::collect_contract_abis(db, entry, compiler::AbiLibraryScope::Main)
        .map_err(|errors| {
            errors
                .into_iter()
                .map(format_abi_collection_error)
                .collect::<Vec<_>>()
                .join("\n")
        })?;
    for (name, abi) in outputs {
        let filename = format!("{name}.abi");
        write_output_file(&PathBuf::from(filename), args.output_dir.as_deref(), &abi)?;
    }
    Ok(())
}

fn format_abi_collection_error(error: compiler::AbiCollectionError) -> String {
    match error {
        compiler::AbiCollectionError::MissingModuleSource { module } => format!(
            "source for reachable module `{}` is unavailable while collecting contract ABIs",
            module.logical_path.join(".")
        ),
        compiler::AbiCollectionError::Render {
            contract, message, ..
        } => format!("failed to render ABI for contract `{contract}`: {message}"),
        compiler::AbiCollectionError::NameCollision {
            name,
            first_module,
            second_module,
        } => {
            let filename = format!("{name}.abi");
            let first_module = first_module.logical_path.join(".");
            let second_module = second_module.logical_path.join(".");
            format!(
                "cannot emit `{filename}` for contracts named `{name}` in both `{first_module}` and `{second_module}`; rename one contract to give each ABI a unique output filename"
            )
        }
    }
}

pub(crate) fn maybe_emit_backend_outputs(
    db: &DriverDb,
    entry_file: SourceFile,
    args: &Args,
) -> Result<Vec<Diagnostic>, BackendFailure> {
    if args.emit_hull.is_none()
        && args.emit_yul.is_none()
        && args.emit_sonatina.is_none()
        && args.emit_evm.is_none()
    {
        return Ok(Vec::new());
    }

    let stdout_backends = [
        ("--emit-hull", &args.emit_hull),
        ("--emit-yul", &args.emit_yul),
        ("--emit-sonatina", &args.emit_sonatina),
        ("--emit-evm", &args.emit_evm),
    ]
    .into_iter()
    .filter(|(_, target)| matches!(target.as_ref(), Some(EmitTarget::Stdout)))
    .map(|(option, _)| option)
    .collect::<Vec<_>>();
    if stdout_backends.len() > 1 {
        return Err(BackendFailure::Message(format!(
            "cannot write multiple backend outputs to stdout: {}",
            stdout_backends.join(", ")
        )));
    }

    let compiler::CheckedHull {
        program,
        diagnostics,
    } = compiler::build_checked_hull(db, entry_file, args.specialize_options)
        .map_err(BackendFailure::Diagnostics)?;

    if let Some(target) = &args.emit_hull {
        write_emit_output(
            target,
            args.output_dir.as_deref(),
            &hull::pretty_program(db, &program),
        )?;
    }
    if let Some(target) = &args.emit_yul {
        let yul = yul::render_hull_program_object(db, &program, args.emit_yul_object.as_deref())
            .map_err(|err| BackendFailure::Message(format!("Yul translation failed:\n  {err}")))?;
        write_emit_output(target, args.output_dir.as_deref(), &yul)?;
    }
    if let Some(target) = &args.emit_sonatina {
        let sonatina = sonatina::render_hull_program(db, &program).map_err(|err| {
            BackendFailure::Message(format!("Sonatina translation failed:\n  {err}"))
        })?;
        write_emit_output(target, args.output_dir.as_deref(), &sonatina)?;
    }
    if let Some(target) = &args.emit_evm {
        let code = emit_evm_code(db, &program, args)?;
        write_emit_output(target, args.output_dir.as_deref(), &code)?;
    }
    Ok(diagnostics)
}

/// Generates EVM bytecode with Sonatina and renders one object as `0x`-prefixed hex.
///
/// A program with contracts emits the creation code of the selected contract.
/// A program without contracts has no constructor, so its runtime code is
/// emitted instead.
fn emit_evm_code<'db>(
    db: &'db DriverDb,
    program: &hull::Program<'db>,
    args: &Args,
) -> Result<String, BackendFailure> {
    let objects = sonatina::compile_hull_program_to_evm(
        db,
        program,
        &sonatina::EvmCodegenOptions {
            opt_level: args.opt_level,
            optimize_runs: args.optimize_runs,
        },
    )
    .map_err(|err| BackendFailure::Message(format!("{err}")))?;
    let object = if program.objects.is_empty() {
        objects.first()
    } else {
        let names = program
            .objects
            .iter()
            .map(|object| object.name.as_str())
            .collect::<Vec<_>>();
        let name = match (args.emit_evm_object.as_deref(), names.as_slice()) {
            (Some(name), _) => name,
            (None, [name]) => name,
            (None, _) => {
                return Err(BackendFailure::Message(format!(
                    "EVM output requires one top-level object; found {} ({}); select one with --emit-evm-object",
                    names.len(),
                    names.join(", ")
                )));
            }
        };
        let object = objects.iter().find(|object| object.name == name);
        if object.is_none() {
            return Err(BackendFailure::Message(format!(
                "EVM object `{name}` not found; available top-level objects: {}",
                names.join(", ")
            )));
        }
        object
    }
    .ok_or_else(|| BackendFailure::Message("Sonatina produced no EVM objects".to_owned()))?;
    let bytes = if program.objects.is_empty() {
        &object.runtime
    } else {
        &object.init
    };
    Ok(format!("0x{}\n", hex_string(bytes)))
}

fn hex_string(bytes: &[u8]) -> String {
    use std::fmt::Write as _;

    bytes.iter().fold(String::new(), |mut hex, byte| {
        let _ = write!(hex, "{byte:02x}");
        hex
    })
}

fn write_emit_output(
    target: &EmitTarget,
    output_dir: Option<&Path>,
    content: &str,
) -> Result<(), BackendFailure> {
    match target {
        EmitTarget::Stdout => {
            print!("{content}");
            Ok(())
        }
        EmitTarget::File(path) => {
            write_output_file(path, output_dir, content).map_err(BackendFailure::Message)
        }
    }
}

fn write_output_file(path: &Path, output_dir: Option<&Path>, content: &str) -> Result<(), String> {
    let path = emit_file_path(path, output_dir);
    if let Some(parent) = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)
            .map_err(|err| format!("failed to create `{}`: {err}", parent.display()))?;
    }
    fs::write(&path, content).map_err(|err| format!("failed to write `{}`: {err}", path.display()))
}

fn emit_file_path(path: &Path, output_dir: Option<&Path>) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Some(output_dir) = output_dir {
        output_dir.join(path)
    } else {
        path.to_path_buf()
    }
}
