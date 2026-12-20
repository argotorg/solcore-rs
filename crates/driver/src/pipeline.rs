use std::{collections::BTreeMap, env, ffi::OsString, fs};

use hir::diag::DiagnosticLevel;
use nameres::{LibraryId, ModuleTree, module_id_from_key, module_key_for_path};

use crate::{
    args::{ParsedArgs, help_text, parse_args, prove_help_text, usage_text},
    db::DriverDb,
    diagnostics::{apply_warning_policy, render_diagnostics},
    emit::{
        BackendFailure, Outputs, abi_outputs, backend_outputs, backend_requested, sail_documents,
        sail_outputs,
    },
    modules::load_reachable_modules,
    paths::{
        absolutize, module_fs_snapshot_for_roots, resolve_main_root, resolve_std_root,
        source_file_for_path,
    },
    prove::{ProofBuild, ProveTarget},
    trace::init_tracing,
};

pub(crate) fn run_compiler() {
    let mut raw_args = env::args_os();
    let program = raw_args
        .next()
        .unwrap_or_else(|| OsString::from("solcore-driver"));
    let program = program.to_string_lossy();
    let (args, proof_build) = match parse_args(raw_args.collect()) {
        Ok(ParsedArgs::Run(args)) => (*args, None),
        Ok(ParsedArgs::Project(command, path)) => {
            if let Err(message) = crate::project::create(command, &path) {
                eprintln!("{message}");
                std::process::exit(1);
            }
            return;
        }
        Ok(ParsedArgs::Prove(options)) => match ProofBuild::configure(options) {
            Ok(ProveTarget::Program(args, proof_build)) => (*args, Some(proof_build)),
            Ok(ProveTarget::Std(std_root, proof_build)) => match proof_build.run_std(&std_root) {
                Ok(code) => std::process::exit(code),
                Err(message) => {
                    eprintln!("{message}");
                    std::process::exit(1);
                }
            },
            Err(message) => {
                eprintln!("{message}");
                std::process::exit(1);
            }
        },
        Ok(ParsedArgs::StandardJson) => {
            crate::standard_json::run();
            return;
        }
        Ok(ParsedArgs::Help) => {
            print!("{}", help_text(program.as_ref()));
            return;
        }
        Ok(ParsedArgs::ProjectHelp(command)) => {
            print!("{}", command.help(&program));
            return;
        }
        Ok(ParsedArgs::ProveHelp) => {
            print!("{}", prove_help_text(program.as_ref()));
            return;
        }
        Ok(ParsedArgs::Version) => {
            println!("solcore {}", env!("CARGO_PKG_VERSION"));
            return;
        }
        Err(message) => {
            eprintln!("{message}");
            eprintln!("{}", usage_text(&program, env::args_os().nth(1).as_deref()));
            std::process::exit(2);
        }
    };
    init_tracing(args.trace);

    let input_path = match absolutize(&args.input) {
        Ok(path) => path,
        Err(err) => {
            eprintln!("failed to resolve `{}`: {err}", args.input.display());
            std::process::exit(1);
        }
    };
    let source = match fs::read_to_string(&input_path) {
        Ok(source) => source,
        Err(err) => {
            eprintln!("failed to read `{}`: {err}", input_path.display());
            std::process::exit(1);
        }
    };

    let main_root = match resolve_main_root(&args, &input_path) {
        Ok(path) => path,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };
    let std_root = match resolve_std_root(&args) {
        Ok(path) => path,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };
    let external_roots = args
        .external_roots
        .iter()
        .map(|(name, path)| {
            absolutize(path)
                .map(|path| (name.clone(), path))
                .map_err(|err| format!("failed to resolve `{}`: {err}", path.display()))
        })
        .collect::<Result<BTreeMap<_, _>, _>>();
    let external_roots = match external_roots {
        Ok(roots) => roots,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };

    let mut db = DriverDb::new();
    db.module_tree = Some(ModuleTree::new(
        &db,
        main_root.clone(),
        std_root.clone(),
        external_roots.clone(),
    ));
    let entry_key = match module_key_for_path(LibraryId::Main, &main_root, &input_path) {
        Some(key) => key,
        None => {
            eprintln!(
                "source file `{}` is outside module root `{}`",
                input_path.display(),
                main_root.display()
            );
            std::process::exit(1);
        }
    };
    let entry_file = match source_file_for_path(&db, &input_path, source) {
        Ok(file) => file,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };
    db.module_files.insert(entry_key.clone(), entry_file);
    db.sync_module_file_snapshot();

    db.module_fs_snapshot = Some(module_fs_snapshot_for_roots(
        &db,
        std::iter::once(main_root.as_path())
            .chain(std::iter::once(std_root.as_path()))
            .chain(external_roots.values().map(|path| path.as_path())),
        |_, _| {},
    ));

    if let Err(message) = load_reachable_modules(&mut db, entry_key.clone()) {
        eprintln!("{message}");
        std::process::exit(1);
    }

    let entry = module_id_from_key(&db, &entry_key);
    let mut diagnostics = compiler::collect_frontend_diagnostics(&db, entry);
    apply_warning_policy(&mut diagnostics, args.warning_policy);
    let has_errors = diagnostics
        .iter()
        .any(|diagnostic| diagnostic.level == DiagnosticLevel::Error);
    if !diagnostics.is_empty() {
        eprint!("{}", render_diagnostics(&db, &diagnostics, &args));
    }
    if !has_errors {
        // The compile-time evaluator runs for every output. When no backend
        // runs it, the specializer runs here for its diagnostics alone,
        // before anything is written; its program is discarded.
        if !backend_requested(&args) {
            let mut diagnostics =
                compiler::check_specialization(&db, entry_file, args.specialize_options);
            apply_warning_policy(&mut diagnostics, args.warning_policy);
            if !diagnostics.is_empty() {
                eprint!("{}", render_diagnostics(&db, &diagnostics, &args));
            }
            if diagnostics
                .iter()
                .any(|diagnostic| diagnostic.level == DiagnosticLevel::Error)
            {
                std::process::exit(1);
            }
        }
        if let Some(build) = proof_build {
            match sail_documents(&db, entry_file, &args).and_then(|docs| build.run(docs, &std_root))
            {
                Ok(code) => std::process::exit(code),
                Err(message) => {
                    eprintln!("{message}");
                    std::process::exit(1);
                }
            }
        }
        // Every output is made before any is written, so a run that fails
        // leaves none of its own and replaces none of an earlier run.
        let mut outputs = Outputs::default();
        if let Err(message) = abi_outputs(&db, entry, &args, &mut outputs)
            .and_then(|()| sail_outputs(&db, entry_file, &args, &mut outputs))
        {
            eprintln!("{message}");
            std::process::exit(1);
        }
        let mut diagnostics = match backend_outputs(
            &db,
            entry_file,
            &entry_key.logical_path,
            &args,
            &mut outputs,
        ) {
            Ok(diagnostics) => diagnostics,
            Err(BackendFailure::Diagnostics(mut diagnostics)) => {
                apply_warning_policy(&mut diagnostics, args.warning_policy);
                eprint!("{}", render_diagnostics(&db, &diagnostics, &args));
                std::process::exit(1);
            }
            Err(BackendFailure::Message(message)) => {
                eprintln!("{message}");
                std::process::exit(1);
            }
        };
        apply_warning_policy(&mut diagnostics, args.warning_policy);
        let failed = diagnostics
            .iter()
            .any(|diagnostic| diagnostic.level == DiagnosticLevel::Error);
        if !failed && let Err(message) = outputs.write(args.output_dir.as_deref()) {
            eprintln!("{message}");
            std::process::exit(1);
        }
        if !diagnostics.is_empty() {
            eprint!("{}", render_diagnostics(&db, &diagnostics, &args));
        }
        if failed {
            std::process::exit(1);
        }
        return;
    }

    std::process::exit(1);
}
