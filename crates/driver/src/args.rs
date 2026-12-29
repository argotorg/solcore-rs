use std::{
    collections::BTreeMap,
    env,
    ffi::{OsStr, OsString},
    path::PathBuf,
};

const DEFAULT_DIAGNOSTIC_WIDTH: usize = 100;

pub(crate) enum ParsedArgs {
    Run(Box<Args>),
    Project(ProjectCommand, PathBuf),
    Prove(ProveArgs),
    StandardJson,
    Help,
    ProjectHelp(ProjectCommand),
    ProveHelp,
    Version,
}

#[derive(Clone, Copy)]
pub(crate) enum ProjectCommand {
    New,
    Init,
}

impl ProjectCommand {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::New => "new",
            Self::Init => "init",
        }
    }

    pub(crate) fn help(self, program: &str) -> String {
        let (usage, description) = match self {
            Self::New => ("new <path>", "The path must not exist."),
            Self::Init => (
                "init [<path>]",
                "The path defaults to the current directory. If any project file exists, nothing is written.",
            ),
        };
        format!(
            "Usage: {program} {usage}\n\nCreate a project with source in src/main.sol and proofs in proofs/.\n{description}\n"
        )
    }
}

#[derive(Default)]
pub(crate) struct ProveArgs {
    pub(crate) manifest_path: Option<PathBuf>,
    pub(crate) std_root: Option<PathBuf>,
    pub(crate) no_build: bool,
}

/// Parsed command-line arguments for a compiler run.
pub(crate) struct Args {
    /// Input source file.
    pub(crate) input: PathBuf,
    /// Optional main library root override.
    pub(crate) main_root: Option<PathBuf>,
    /// Optional std library root override.
    pub(crate) std_root: Option<PathBuf>,
    /// External library roots passed as `NAME=PATH`.
    pub(crate) external_roots: Vec<(String, PathBuf)>,
    /// Enables compact tracing output when `RUST_LOG` is not set.
    pub(crate) trace: bool,
    /// Diagnostic color policy.
    pub(crate) color: ColorChoice,
    /// Diagnostic Unicode decoration policy.
    pub(crate) unicode: UnicodeChoice,
    /// Diagnostic output width, if explicitly configured.
    pub(crate) diagnostic_width: Option<usize>,
    /// Diagnostic output format.
    pub(crate) diagnostic_format: DiagnosticFormat,
    /// Warning rendering/escalation policy.
    pub(crate) warning_policy: WarningPolicy,
    /// Optional output directory for emitted artifact files.
    pub(crate) output_dir: Option<PathBuf>,
    /// Emits one ABI JSON file per reachable local contract.
    pub(crate) emit_abi: bool,
    /// Writes one SAIL document per reachable library (`<library>.sail.json`).
    pub(crate) emit_sail: bool,
    /// Writes the object sidecar beside the SAIL documents; implies `emit_sail`.
    pub(crate) emit_sail_objects: bool,
    /// The solc that assembles the sidecar's Yul objects.
    pub(crate) solc: Option<PathBuf>,
    /// Library bindings for the sidecar: the identifier as `linkersymbol` spells it
    /// (`source:Name`) and the address's 20 bytes.
    pub(crate) link_libraries: Vec<(String, [u8; 20])>,
    /// Optional Hull output target.
    pub(crate) emit_hull: Option<EmitTarget>,
    /// Optional Yul output target.
    pub(crate) emit_yul: Option<EmitTarget>,
    /// Optional Sonatina IR output target.
    pub(crate) emit_sonatina: Option<EmitTarget>,
    /// Optional EVM creation bytecode output target.
    pub(crate) emit_evm: Option<EmitTarget>,
    /// Optional top-level Yul object selection for strict-assembly output.
    pub(crate) emit_yul_object: Option<String>,
    /// Optional top-level object selection for EVM bytecode output.
    pub(crate) emit_evm_object: Option<String>,
    /// Expected number of runtime executions Sonatina optimizes EVM code for.
    /// Optimization level for EVM code, as `sonatina build -O`.
    pub(crate) opt_level: Option<sonatina::EvmOptLevel>,
    pub(crate) optimize_runs: Option<u64>,
    /// Resource limits used by monomorphization and partial evaluation.
    pub(crate) specialize_options: specialize::SpecializeOptions,
}

impl Args {
    pub(crate) fn for_prove(
        input: PathBuf,
        std_root: Option<PathBuf>,
        external_roots: Vec<(String, PathBuf)>,
    ) -> Result<Self, String> {
        validate_input(&input)?;
        Ok(Self::prove_defaults(input, std_root, external_roots))
    }

    /// The options for std's own proofs: std is compiled alone, so `input` names its root
    /// and no entry is read.
    pub(crate) fn for_std_prove(std_root: PathBuf) -> Self {
        Self::prove_defaults(std_root.clone(), Some(std_root), Vec::new())
    }

    fn prove_defaults(
        input: PathBuf,
        std_root: Option<PathBuf>,
        external_roots: Vec<(String, PathBuf)>,
    ) -> Self {
        Self {
            input,
            main_root: None,
            std_root,
            external_roots,
            trace: false,
            color: ColorChoice::Auto,
            unicode: UnicodeChoice::Auto,
            diagnostic_width: None,
            diagnostic_format: DiagnosticFormat::Human,
            warning_policy: WarningPolicy::Default,
            output_dir: None,
            emit_abi: false,
            emit_sail: false,
            emit_sail_objects: false,
            solc: None,
            link_libraries: Vec::new(),
            emit_hull: None,
            emit_yul: None,
            emit_sonatina: None,
            emit_evm: None,
            emit_yul_object: None,
            emit_evm_object: None,
            opt_level: None,
            optimize_runs: None,
            specialize_options: specialize::SpecializeOptions::default(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EmitTarget {
    Stdout,
    File(PathBuf),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ColorChoice {
    Auto,
    Always,
    Never,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnicodeChoice {
    Auto,
    Always,
    Never,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DiagnosticFormat {
    Human,
    Short,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WarningPolicy {
    Default,
    Always,
    Never,
    Deny,
}

/// Parses command-line arguments.
///
/// The driver accepts exactly one input file and zero or more external library
/// roots via `--external-lib NAME=PATH`, `--external-lib=NAME=PATH`, `--lib`,
/// or `--lib=`.
pub(crate) fn parse_args(args: Vec<OsString>) -> Result<ParsedArgs, String> {
    match args.first().and_then(|arg| arg.to_str()) {
        Some("new") => return parse_project_args(ProjectCommand::New, &args[1..]),
        Some("init") => return parse_project_args(ProjectCommand::Init, &args[1..]),
        Some("prove") => return parse_prove_args(args.into_iter().skip(1)),
        _ => {}
    }
    if args.len() == 1 && args[0] == OsStr::new("--standard-json") {
        return Ok(ParsedArgs::StandardJson);
    }
    if args.iter().any(|arg| arg == OsStr::new("--standard-json")) {
        return Err("--standard-json must be used without other options".to_owned());
    }

    let mut input = None;
    let mut main_root = None;
    let mut std_root = None;
    let mut external_roots = Vec::new();
    let mut trace = false;
    let mut color = ColorChoice::Auto;
    let mut unicode = UnicodeChoice::Auto;
    let mut diagnostic_width = None;
    let mut diagnostic_format = DiagnosticFormat::Human;
    let mut warning_policy = WarningPolicy::Default;
    let mut output_dir = None;
    let mut emit_abi = false;
    let mut emit_sail = false;
    let mut emit_sail_objects = false;
    let mut solc = None;
    let mut link_libraries = Vec::new();
    let mut emit_hull = None;
    let mut emit_yul = None;
    let mut emit_sonatina = None;
    let mut emit_evm = None;
    let mut emit_yul_object = None;
    let mut emit_evm_object = None;
    let mut opt_level = None;
    let mut optimize_runs = None;
    let mut specialize_options = specialize::SpecializeOptions::default();
    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        if arg.to_str().is_none() {
            if let Some(value) = strip_os_prefix(&arg, "--file=") {
                if value.as_os_str().is_empty() {
                    return Err("--file= requires FILE".to_owned());
                }
                set_input(&mut input, PathBuf::from(value))?;
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--emit-hull=") {
                if value.as_os_str().is_empty() {
                    return Err("--emit-hull= requires FILE".to_owned());
                }
                emit_hull = Some(EmitTarget::File(PathBuf::from(value)));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--emit-yul=") {
                if value.as_os_str().is_empty() {
                    return Err("--emit-yul= requires FILE".to_owned());
                }
                emit_yul = Some(EmitTarget::File(PathBuf::from(value)));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--emit-sonatina=") {
                if value.as_os_str().is_empty() {
                    return Err("--emit-sonatina= requires FILE".to_owned());
                }
                emit_sonatina = Some(EmitTarget::File(PathBuf::from(value)));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--emit-evm=") {
                if value.as_os_str().is_empty() {
                    return Err("--emit-evm= requires FILE".to_owned());
                }
                emit_evm = Some(EmitTarget::File(PathBuf::from(value)));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--solc=") {
                if value.as_os_str().is_empty() {
                    return Err("--solc= requires PATH".to_owned());
                }
                solc = Some(PathBuf::from(value));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--root=") {
                if value.as_os_str().is_empty() {
                    return Err("--root= requires DIR".to_owned());
                }
                main_root = Some(PathBuf::from(value));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--std-root=") {
                if value.as_os_str().is_empty() {
                    return Err("--std-root= requires DIR".to_owned());
                }
                std_root = Some(PathBuf::from(value));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--include=") {
                if value.as_os_str().is_empty() {
                    return Err("--include= requires DIR".to_owned());
                }
                std_root = Some(PathBuf::from(value));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--output-dir=") {
                if value.as_os_str().is_empty() {
                    return Err("--output-dir= requires DIR".to_owned());
                }
                output_dir = Some(PathBuf::from(value));
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--external-lib=") {
                external_roots.push(parse_external_root(value)?);
                continue;
            }
            if let Some(value) = strip_os_prefix(&arg, "--lib=") {
                external_roots.push(parse_external_root(value)?);
                continue;
            }
            if os_arg_starts_with(&arg, "-") {
                return Err(format!(
                    "unknown non-UTF-8 option `{}`",
                    arg.to_string_lossy()
                ));
            }
            set_input(&mut input, PathBuf::from(arg))?;
            continue;
        }

        let arg_str = arg.to_str();
        match arg_str {
            Some("-h" | "--help") => return Ok(ParsedArgs::Help),
            Some("-V" | "--version") => return Ok(ParsedArgs::Version),
            Some("--trace") => {
                trace = true;
            }
            Some(option @ ("-f" | "--file")) => {
                let value = next_path_option_value(&mut iter, option, "FILE")?;
                set_input(&mut input, value)?;
            }
            Some("--root") => {
                main_root = Some(next_path_option_value(&mut iter, "--root", "DIR")?);
            }
            Some(option @ ("--std-root" | "--include" | "-i")) => {
                std_root = Some(next_path_option_value(&mut iter, option, "DIR")?);
            }
            Some("--color") => {
                let value = next_string_option_value(&mut iter, "--color", "auto|always|never")?;
                color = parse_color_choice(&value)?;
            }
            Some("--unicode") => {
                let value = next_string_option_value(&mut iter, "--unicode", "auto|always|never")?;
                unicode = parse_unicode_choice(&value)?;
            }
            Some("--diagnostic-width") => {
                let value = next_string_option_value(&mut iter, "--diagnostic-width", "N")?;
                diagnostic_width = Some(parse_diagnostic_width(&value)?);
            }
            Some("--diagnostic-format") => {
                let value =
                    next_string_option_value(&mut iter, "--diagnostic-format", "human|short")?;
                diagnostic_format = parse_diagnostic_format(&value)?;
            }
            Some("--warnings") => {
                let value =
                    next_string_option_value(&mut iter, "--warnings", "default|always|never|deny")?;
                warning_policy = parse_warning_policy(&value)?;
            }
            Some(option @ ("-o" | "--output-dir")) => {
                output_dir = Some(next_path_option_value(&mut iter, option, "DIR")?);
            }
            Some("--abi") => {
                emit_abi = true;
            }
            Some("--emit-sail") => {
                emit_sail = true;
            }
            Some("--emit-sail-objects") => {
                emit_sail_objects = true;
            }
            Some(arg) if arg.starts_with("--emit-sail-objects=") => {
                parse_sail_objects_backend(&arg["--emit-sail-objects=".len()..])?;
                emit_sail_objects = true;
            }
            Some("--solc") => {
                solc = Some(next_path_option_value(&mut iter, "--solc", "PATH")?);
            }
            Some(arg) if arg.starts_with("--solc=") => {
                let value = &arg["--solc=".len()..];
                if value.is_empty() {
                    return Err("--solc= requires PATH".to_owned());
                }
                solc = Some(PathBuf::from(value));
            }
            Some("--link-library") => {
                let value =
                    next_string_option_value(&mut iter, "--link-library", "SOURCE:NAME=ADDRESS")?;
                link_libraries.push(parse_link_library(&value)?);
            }
            Some(arg) if arg.starts_with("--link-library=") => {
                link_libraries.push(parse_link_library(&arg["--link-library=".len()..])?);
            }
            Some("--emit-hull") => {
                emit_hull = Some(EmitTarget::Stdout);
            }
            Some("--emit-yul") => {
                emit_yul = Some(EmitTarget::Stdout);
            }
            Some("--emit-sonatina") => {
                emit_sonatina = Some(EmitTarget::Stdout);
            }
            Some("--emit-evm") => {
                emit_evm = Some(EmitTarget::Stdout);
            }
            Some("--emit-evm-object") => {
                let value = next_string_option_value(&mut iter, "--emit-evm-object", "NAME")?;
                emit_evm_object = Some(value);
            }
            Some(option @ ("-O" | "--opt-level")) => {
                let value = next_string_option_value(&mut iter, option, "LEVEL")?;
                opt_level = Some(parse_opt_level(&value)?);
            }
            Some("--optimize-runs") => {
                let value = next_string_option_value(&mut iter, "--optimize-runs", "N")?;
                optimize_runs = Some(parse_optimize_runs(&value)?);
            }
            Some("--emit-yul-object") => {
                let value = next_string_option_value(&mut iter, "--emit-yul-object", "NAME")?;
                emit_yul_object = Some(value);
            }
            Some("--pe-fuel") => {
                let value = next_string_option_value(&mut iter, "--pe-fuel", "N")?;
                specialize_options.eval_fuel = parse_positive_limit("--pe-fuel", &value)?;
            }
            Some("--pe-depth") => {
                let value = next_string_option_value(&mut iter, "--pe-depth", "N")?;
                specialize_options.max_depth = parse_positive_limit("--pe-depth", &value)?;
            }
            Some("--pe-max-instantiations") => {
                let value = next_string_option_value(&mut iter, "--pe-max-instantiations", "N")?;
                specialize_options.max_instantiations =
                    parse_positive_limit("--pe-max-instantiations", &value)?;
            }
            Some("--pe-max-type-nodes") => {
                let value = next_string_option_value(&mut iter, "--pe-max-type-nodes", "N")?;
                specialize_options.max_type_nodes =
                    parse_positive_limit("--pe-max-type-nodes", &value)?;
            }
            Some(option @ ("--external-lib" | "--lib")) => {
                let value = next_os_option_value(&mut iter, option, "NAME=PATH")?;
                external_roots.push(parse_external_root(value)?);
            }
            Some(arg) if arg.starts_with("--emit-yul-object=") => {
                let value = &arg["--emit-yul-object=".len()..];
                if value.is_empty() {
                    return Err("--emit-yul-object= requires NAME".to_owned());
                }
                emit_yul_object = Some(value.to_owned());
            }
            Some(arg) if arg.starts_with("--emit-evm-object=") => {
                let value = &arg["--emit-evm-object=".len()..];
                if value.is_empty() {
                    return Err("--emit-evm-object= requires NAME".to_owned());
                }
                emit_evm_object = Some(value.to_owned());
            }
            Some(arg) if arg.starts_with("--opt-level=") => {
                opt_level = Some(parse_opt_level(&arg["--opt-level=".len()..])?);
            }
            Some(arg) if arg.starts_with("-O") => {
                opt_level = Some(parse_opt_level(&arg["-O".len()..])?);
            }
            Some(arg) if arg.starts_with("--optimize-runs=") => {
                optimize_runs = Some(parse_optimize_runs(&arg["--optimize-runs=".len()..])?);
            }
            Some(arg) if arg.starts_with("--pe-fuel=") => {
                specialize_options.eval_fuel =
                    parse_positive_limit("--pe-fuel", &arg["--pe-fuel=".len()..])?;
            }
            Some(arg) if arg.starts_with("--pe-depth=") => {
                specialize_options.max_depth =
                    parse_positive_limit("--pe-depth", &arg["--pe-depth=".len()..])?;
            }
            Some(arg) if arg.starts_with("--pe-max-instantiations=") => {
                specialize_options.max_instantiations = parse_positive_limit(
                    "--pe-max-instantiations",
                    &arg["--pe-max-instantiations=".len()..],
                )?;
            }
            Some(arg) if arg.starts_with("--pe-max-type-nodes=") => {
                specialize_options.max_type_nodes = parse_positive_limit(
                    "--pe-max-type-nodes",
                    &arg["--pe-max-type-nodes=".len()..],
                )?;
            }
            Some(arg) if arg.starts_with("--color=") => {
                color = parse_color_choice(&arg["--color=".len()..])?;
            }
            Some(arg) if arg.starts_with("--unicode=") => {
                unicode = parse_unicode_choice(&arg["--unicode=".len()..])?;
            }
            Some(arg) if arg.starts_with("--diagnostic-width=") => {
                diagnostic_width =
                    Some(parse_diagnostic_width(&arg["--diagnostic-width=".len()..])?);
            }
            Some(arg) if arg.starts_with("--diagnostic-format=") => {
                diagnostic_format = parse_diagnostic_format(&arg["--diagnostic-format=".len()..])?;
            }
            Some(arg) if arg.starts_with("--warnings=") => {
                warning_policy = parse_warning_policy(&arg["--warnings=".len()..])?;
            }
            Some(arg) if arg.starts_with("--file=") => {
                let value = &arg["--file=".len()..];
                if value.is_empty() {
                    return Err("--file= requires FILE".to_owned());
                }
                set_input(&mut input, PathBuf::from(value))?;
            }
            Some(arg) if arg.starts_with("--emit-hull=") => {
                let value = &arg["--emit-hull=".len()..];
                if value.is_empty() {
                    return Err("--emit-hull= requires FILE".to_owned());
                }
                emit_hull = Some(EmitTarget::File(PathBuf::from(value)));
            }
            Some(arg) if arg.starts_with("--emit-yul=") => {
                let value = &arg["--emit-yul=".len()..];
                if value.is_empty() {
                    return Err("--emit-yul= requires FILE".to_owned());
                }
                emit_yul = Some(EmitTarget::File(PathBuf::from(value)));
            }
            Some(arg) if arg.starts_with("--emit-sonatina=") => {
                let value = &arg["--emit-sonatina=".len()..];
                if value.is_empty() {
                    return Err("--emit-sonatina= requires FILE".to_owned());
                }
                emit_sonatina = Some(EmitTarget::File(PathBuf::from(value)));
            }
            Some(arg) if arg.starts_with("--emit-evm=") => {
                let value = &arg["--emit-evm=".len()..];
                if value.is_empty() {
                    return Err("--emit-evm= requires FILE".to_owned());
                }
                emit_evm = Some(EmitTarget::File(PathBuf::from(value)));
            }
            Some(arg) if arg.starts_with("--root=") => {
                let value = &arg["--root=".len()..];
                if value.is_empty() {
                    return Err("--root= requires DIR".to_owned());
                }
                main_root = Some(PathBuf::from(value));
            }
            Some(arg) if arg.starts_with("--std-root=") => {
                let value = &arg["--std-root=".len()..];
                if value.is_empty() {
                    return Err("--std-root= requires DIR".to_owned());
                }
                std_root = Some(PathBuf::from(value));
            }
            Some(arg) if arg.starts_with("--include=") => {
                let value = &arg["--include=".len()..];
                if value.is_empty() {
                    return Err("--include= requires DIR".to_owned());
                }
                std_root = Some(PathBuf::from(value));
            }
            Some(arg) if arg.starts_with("--output-dir=") => {
                let value = &arg["--output-dir=".len()..];
                if value.is_empty() {
                    return Err("--output-dir= requires DIR".to_owned());
                }
                output_dir = Some(PathBuf::from(value));
            }
            Some(arg) if arg.starts_with("--external-lib=") => {
                external_roots.push(parse_external_root(OsString::from(
                    &arg["--external-lib=".len()..],
                ))?);
            }
            Some(arg) if arg.starts_with("--lib=") => {
                external_roots.push(parse_external_root(OsString::from(&arg["--lib=".len()..]))?);
            }
            Some(arg) if arg.starts_with('-') => {
                return Err(format!("unknown option `{arg}`"));
            }
            _ => {
                set_input(&mut input, PathBuf::from(arg))?;
            }
        }
    }

    let Some(input) = input else {
        return Err("missing input file".to_owned());
    };
    validate_input(&input)?;
    if emit_yul_object.is_some() && emit_yul.is_none() {
        return Err("--emit-yul-object requires --emit-yul".to_owned());
    }
    if !emit_sail_objects && solc.is_some() {
        return Err("--solc requires --emit-sail-objects".to_owned());
    }
    if !emit_sail_objects && !link_libraries.is_empty() {
        return Err("--link-library requires --emit-sail-objects".to_owned());
    }
    for (index, (identifier, _)) in link_libraries.iter().enumerate() {
        if link_libraries[..index]
            .iter()
            .any(|(earlier, _)| earlier == identifier)
        {
            return Err(format!("--link-library binds `{identifier}` twice"));
        }
    }
    check_distinct_library_names(
        external_roots.iter().map(|(name, _)| name.as_str()),
        "given with `--lib`",
    )?;
    // The sidecar is keyed by the hashes of the SAIL documents written beside it.
    let emit_sail = emit_sail || emit_sail_objects;
    if emit_evm_object.is_some() && emit_evm.is_none() {
        return Err("--emit-evm-object requires --emit-evm".to_owned());
    }
    if opt_level.is_some() && emit_evm.is_none() {
        return Err("-O requires --emit-evm".to_owned());
    }
    if optimize_runs.is_some() && emit_evm.is_none() {
        return Err("--optimize-runs requires --emit-evm".to_owned());
    }
    sonatina::EvmCodegenOptions {
        opt_level,
        optimize_runs,
    }
    .resolve_opt_level()?;
    Ok(ParsedArgs::Run(Box::new(Args {
        input,
        main_root,
        std_root,
        external_roots,
        trace,
        color,
        unicode,
        diagnostic_width,
        diagnostic_format,
        warning_policy,
        output_dir,
        emit_abi,
        emit_sail,
        emit_sail_objects,
        solc,
        link_libraries,
        emit_hull,
        emit_yul,
        emit_sonatina,
        emit_evm,
        emit_yul_object,
        emit_evm_object,
        opt_level,
        optimize_runs,
        specialize_options,
    })))
}

fn parse_project_args(command: ProjectCommand, args: &[OsString]) -> Result<ParsedArgs, String> {
    let name = command.name();
    let path = match args {
        [] => match command {
            ProjectCommand::New => return Err("new requires a path".to_owned()),
            ProjectCommand::Init => PathBuf::from("."),
        },
        [arg] => match arg.to_str() {
            Some("-h" | "--help") => return Ok(ParsedArgs::ProjectHelp(command)),
            Some("-V" | "--version") => return Ok(ParsedArgs::Version),
            _ if os_arg_starts_with(arg, "-") => {
                return Err(format!(
                    "unknown argument for {name} `{}`",
                    arg.to_string_lossy()
                ));
            }
            _ => PathBuf::from(arg),
        },
        [separator, path] if separator == "--" => PathBuf::from(path),
        _ => return Err(format!("expected one path for {name}")),
    };
    if path.as_os_str().is_empty() {
        return Err(format!("{name} requires a nonempty path"));
    }
    Ok(ParsedArgs::Project(command, path))
}

fn parse_prove_args(mut iter: impl Iterator<Item = OsString>) -> Result<ParsedArgs, String> {
    let mut args = ProveArgs::default();
    while let Some(arg) = iter.next() {
        let (destination, value, option, value_name) = match arg.to_str() {
            Some("-h" | "--help") => return Ok(ParsedArgs::ProveHelp),
            Some("-V" | "--version") => return Ok(ParsedArgs::Version),
            Some("--no-build") => {
                args.no_build = true;
                continue;
            }
            Some("--manifest-path") => (&mut args.manifest_path, None, "--manifest-path", "PATH"),
            Some("--std-root") => (&mut args.std_root, None, "--std-root", "DIR"),
            _ => {
                if let Some(value) = strip_os_prefix(&arg, "--manifest-path=") {
                    (
                        &mut args.manifest_path,
                        Some(value),
                        "--manifest-path",
                        "PATH",
                    )
                } else if let Some(value) = strip_os_prefix(&arg, "--std-root=") {
                    (&mut args.std_root, Some(value), "--std-root", "DIR")
                } else {
                    return Err(format!(
                        "unknown argument for prove `{}`",
                        arg.to_string_lossy()
                    ));
                }
            }
        };
        *destination = Some(match value {
            Some(value) if value.is_empty() => {
                return Err(format!("{option}= requires {value_name}"));
            }
            Some(value) => PathBuf::from(value),
            None => next_path_option_value(&mut iter, option, value_name)?,
        });
    }
    Ok(ParsedArgs::Prove(args))
}

/// The sidecar is assembled from the Yul backend's objects. The Sonatina backend
/// is refused: it rejects `setimmutable`, `loadimmutable` and `linkersymbol`,
/// and the driver does not run its code generator.
fn parse_sail_objects_backend(value: &str) -> Result<(), String> {
    match value {
        "yul" => Ok(()),
        "sonatina" => Err(
            "--emit-sail-objects=sonatina is not supported: the object sidecar is assembled \
             from the Yul backend's objects by solc; Sonatina refuses setimmutable, \
             loadimmutable and linkersymbol, and the driver does not run its code generator"
                .to_owned(),
        ),
        _ => Err(format!("--emit-sail-objects must be `yul`, got `{value}`")),
    }
}

/// `SOURCE:NAME=ADDRESS`, split at the last `=`; the address is `0x` and 40
/// hexadecimal digits.
fn parse_link_library(value: &str) -> Result<(String, [u8; 20]), String> {
    let malformed = || format!("--link-library must be SOURCE:NAME=ADDRESS, got `{value}`");
    let (identifier, address) = value.rsplit_once('=').ok_or_else(malformed)?;
    if !identifier.contains(':') || identifier.ends_with(':') {
        return Err(malformed());
    }
    let digits = address
        .strip_prefix("0x")
        .or_else(|| address.strip_prefix("0X"))
        .filter(|digits| digits.len() == 40 && digits.bytes().all(|byte| byte.is_ascii_hexdigit()))
        .ok_or_else(|| {
            format!("--link-library address must be 0x and 40 hexadecimal digits, got `{address}`")
        })?;
    let mut bytes = [0u8; 20];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte =
            u8::from_str_radix(&digits[2 * index..2 * index + 2], 16).map_err(|_| malformed())?;
    }
    Ok((identifier.to_owned(), bytes))
}

fn validate_input(input: &std::path::Path) -> Result<(), String> {
    if input.extension() != Some(OsStr::new("sol")) {
        return Err(format!(
            "input source file `{}` must use the `.sol` extension",
            input.display()
        ));
    }
    Ok(())
}

fn next_os_option_value(
    iter: &mut impl Iterator<Item = OsString>,
    option: &str,
    value_name: &str,
) -> Result<OsString, String> {
    let Some(value) = iter.next() else {
        return Err(format!("{option} requires {value_name}"));
    };
    if value.as_os_str().is_empty() {
        return Err(format!("{option} requires {value_name}"));
    }
    Ok(value)
}

fn set_input(input: &mut Option<PathBuf>, value: PathBuf) -> Result<(), String> {
    if input.replace(value).is_some() {
        return Err("expected exactly one input file".to_owned());
    }
    Ok(())
}

fn next_path_option_value(
    iter: &mut impl Iterator<Item = OsString>,
    option: &str,
    value_name: &str,
) -> Result<PathBuf, String> {
    next_os_option_value(iter, option, value_name).map(PathBuf::from)
}

fn next_string_option_value(
    iter: &mut impl Iterator<Item = OsString>,
    option: &str,
    value_name: &str,
) -> Result<String, String> {
    let value = next_os_option_value(iter, option, value_name)?;
    os_value_to_string(&value, option)
}

fn os_value_to_string(value: &OsStr, option: &str) -> Result<String, String> {
    value
        .to_str()
        .map(ToOwned::to_owned)
        .ok_or_else(|| format!("{option} requires a UTF-8 value"))
}

fn strip_os_prefix(arg: &OsStr, prefix: &str) -> Option<OsString> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};
        arg.as_bytes()
            .strip_prefix(prefix.as_bytes())
            .map(|value| OsString::from_vec(value.to_vec()))
    }
    #[cfg(not(unix))]
    {
        arg.to_str()
            .and_then(|value| value.strip_prefix(prefix))
            .map(OsString::from)
    }
}

fn os_arg_starts_with(arg: &OsStr, prefix: &str) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        arg.as_bytes().starts_with(prefix.as_bytes())
    }
    #[cfg(not(unix))]
    {
        arg.to_str().is_some_and(|value| value.starts_with(prefix))
    }
}

fn parse_external_root(value: OsString) -> Result<(String, PathBuf), String> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::{OsStrExt, OsStringExt};
        let raw = value.as_os_str().as_bytes();
        let Some(eq) = raw.iter().position(|byte| *byte == b'=') else {
            return Err(format!(
                "external library must be NAME=PATH, got `{}`",
                value.to_string_lossy()
            ));
        };
        let (name, path) = raw.split_at(eq);
        let path = &path[1..];
        if name.is_empty() || path.is_empty() {
            return Err(format!(
                "external library must be NAME=PATH, got `{}`",
                value.to_string_lossy()
            ));
        }
        let name = std::str::from_utf8(name)
            .map_err(|_| "external library name must be UTF-8".to_owned())?;
        check_library_name(name, "given with `--lib`")?;
        Ok((
            name.to_owned(),
            PathBuf::from(OsString::from_vec(path.to_vec())),
        ))
    }
    #[cfg(not(unix))]
    {
        let value = os_value_to_string(&value, "--external-lib")?;
        let Some((name, path)) = value.split_once('=') else {
            return Err(format!("external library must be NAME=PATH, got `{value}`"));
        };
        if name.is_empty() || path.is_empty() {
            return Err(format!("external library must be NAME=PATH, got `{value}`"));
        }
        check_library_name(name, "given with `--lib`")?;
        Ok((name.to_owned(), PathBuf::from(path)))
    }
}

/// `std` and `main` name the standard library and the entry's own library, in
/// paths and in SAIL documents, so no other library takes either name, nor a
/// name equal to one of them up to case (see [`folded_library_name`]).
/// `given` says where the name came from.
pub(crate) fn check_library_name(name: &str, given: &str) -> Result<(), String> {
    match (name, folded_library_name(name).as_str()) {
        ("std", _) => Err(format!(
            "a library {given} cannot be named `std`, the standard library's name; use \
             `--std-root PATH` to compile against another std"
        )),
        ("main", _) => Err(format!(
            "a library {given} cannot be named `main`, the name SAIL documents give the \
             entry's own library; give the library another name"
        )),
        (_, reserved @ ("std" | "main")) => Err(format!(
            "a library {given} cannot be named `{name}`, which differs only by case from \
             `{reserved}`: their documents `{name}.sail.json` and `{reserved}.sail.json` are one \
             file where file names ignore case; give the library another name"
        )),
        _ => Ok(()),
    }
}

/// Refuses two of `names` that are equal up to case (see [`folded_library_name`]),
/// the same name twice among them. `given` says where the names came from.
pub(crate) fn check_distinct_library_names<'a>(
    names: impl IntoIterator<Item = &'a str>,
    given: &str,
) -> Result<(), String> {
    let mut seen = BTreeMap::new();
    for name in names {
        if let Some(other) = seen.insert(folded_library_name(name), name) {
            return Err(if other == name {
                format!("library `{name}` is {given} twice")
            } else {
                format!(
                    "libraries `{other}` and `{name}` {given} differ only by case: their \
                     documents `{other}.sail.json` and `{name}.sail.json` are one file where file \
                     names ignore case; give one of them another name"
                )
            });
        }
    }
    Ok(())
}

/// A library's name with its case folded, the form in which library names are
/// compared: each character is mapped to its upper case and that to its lower
/// case, so `Alice` is `alice` and `STRASSE` is `straße`. A library's document
/// is the file `<name>.sail.json`, and `solcore prove` writes its loader under
/// the name with the first letter in upper case. The file systems macOS and
/// Windows use by default ignore case in file names, so two names equal up to
/// case would name one file.
fn folded_library_name(name: &str) -> String {
    name.chars()
        .flat_map(char::to_uppercase)
        .flat_map(char::to_lowercase)
        .collect()
}

fn parse_color_choice(value: &str) -> Result<ColorChoice, String> {
    match value {
        "auto" => Ok(ColorChoice::Auto),
        "always" => Ok(ColorChoice::Always),
        "never" => Ok(ColorChoice::Never),
        _ => Err(format!(
            "--color must be one of auto, always, or never, got `{value}`"
        )),
    }
}

fn parse_unicode_choice(value: &str) -> Result<UnicodeChoice, String> {
    match value {
        "auto" => Ok(UnicodeChoice::Auto),
        "always" => Ok(UnicodeChoice::Always),
        "never" => Ok(UnicodeChoice::Never),
        _ => Err(format!(
            "--unicode must be one of auto, always, or never, got `{value}`"
        )),
    }
}

fn parse_diagnostic_width(value: &str) -> Result<usize, String> {
    let width = value
        .parse::<usize>()
        .map_err(|_| format!("--diagnostic-width requires a positive integer, got `{value}`"))?;
    if width == 0 {
        return Err("--diagnostic-width requires a positive integer, got `0`".to_owned());
    }
    Ok(width)
}

fn parse_positive_limit(option: &str, value: &str) -> Result<usize, String> {
    let limit = value
        .parse::<usize>()
        .map_err(|_| format!("{option} requires a positive integer, got `{value}`"))?;
    if limit == 0 {
        return Err(format!("{option} requires a positive integer, got `0`"));
    }
    Ok(limit)
}

fn parse_opt_level(value: &str) -> Result<sonatina::EvmOptLevel, String> {
    value
        .parse()
        .map_err(|message| format!("-O {value}: {message}"))
}

fn parse_optimize_runs(value: &str) -> Result<u64, String> {
    value
        .parse::<u64>()
        .map_err(|_| format!("--optimize-runs requires a non-negative integer, got `{value}`"))
}

fn parse_diagnostic_format(value: &str) -> Result<DiagnosticFormat, String> {
    match value {
        "human" => Ok(DiagnosticFormat::Human),
        "short" => Ok(DiagnosticFormat::Short),
        _ => Err(format!(
            "--diagnostic-format must be one of human or short, got `{value}`"
        )),
    }
}

fn parse_warning_policy(value: &str) -> Result<WarningPolicy, String> {
    match value {
        "default" => Ok(WarningPolicy::Default),
        "always" => Ok(WarningPolicy::Always),
        "never" => Ok(WarningPolicy::Never),
        "deny" => Ok(WarningPolicy::Deny),
        _ => Err(format!(
            "--warnings must be one of default, always, never, or deny, got `{value}`"
        )),
    }
}

pub(crate) fn default_diagnostic_width() -> usize {
    env::var("COLUMNS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .map(|width| width.max(20))
        .unwrap_or(DEFAULT_DIAGNOSTIC_WIDTH)
}

pub(crate) fn usage_text(program: &str, first: Option<&OsStr>) -> String {
    let (command, args) = match first.and_then(OsStr::to_str) {
        Some("new") => (" new", "<path>"),
        Some("init") => (" init", "[<path>]"),
        Some("prove") => (" prove", "[OPTIONS]"),
        _ => ("", "[OPTIONS] <input.sol>"),
    };
    format!(
        "usage: {program}{command} {args}\ntry `{program}{command} --help` for more information"
    )
}

pub(crate) fn help_text(program: &str) -> String {
    format!(
        "\
Solcore Rust driver

Usage: {program} [OPTIONS] [<input.sol>]
       {program} lsp [--stdio]
       {program} new <path>
       {program} init [<path>]
       {program} prove [OPTIONS]

Commands:
  lsp                                Run the bundled language server over stdin/stdout
  new                                Create a proof project at a path that does not exist
  init                               Create a proof project without overwriting files (default: .)
  prove                              Generate Lean loaders and check proofs (see prove --help)

Options:
  -f, --file FILE                    Input source file (alternative to positional input)
  --root DIR                         Set the main library root (default: input file directory)
  --std-root DIR                     Set the std library root
  -i, --include DIR                  Alias for --std-root
  --external-lib NAME=PATH           Register an external library root for @NAME imports
                                     (NAME is neither `std` nor `main`)
  --lib NAME=PATH                    Alias for --external-lib
  -o, --output-dir DIR               Directory for emitted artifact and ABI files
  --abi                              Emit a JSON ABI file for each contract
  --emit-sail                        Emit one SAIL document per reachable library
  --emit-sail-objects[=yul]          Also write sail-objects.json, each contract's linked sections
                                      assembled by solc from the Yul backend (implies --emit-sail)
  --solc PATH                        The solc for --emit-sail-objects (default: $SOLC, then solc)
  --link-library SOURCE:NAME=ADDRESS Bind a library for --emit-sail-objects
  --emit-hull[=FILE]                 Emit Hull to stdout or FILE
  --emit-yul[=FILE]                  Emit Yul strict assembly to stdout or FILE
  --emit-sonatina[=FILE]             Emit Sonatina IR to stdout or FILE
  --emit-evm[=FILE]                  Emit EVM creation bytecode as 0x-prefixed hex to stdout or FILE
  --emit-yul-object NAME             Select one top-level Yul object for --emit-yul
  --emit-evm-object NAME             Select one top-level object for --emit-evm
  -O, --opt-level LEVEL              Optimization level for --emit-evm: 0, 1, 2 or s (default: 0, or 2 with --optimize-runs)
  --optimize-runs N                  Optimize --emit-evm code for N expected executions (size vs gas)
  --pe-fuel N                        Set partial-evaluation total work fuel (default: 8192)
  --pe-depth N                       Set specialization/evaluator depth (default: 128)
  --pe-max-instantiations N          Set specialization instance limit (default: 2048)
  --pe-max-type-nodes N              Set specialized type-size limit (default: 4096)
  --color auto|always|never          Configure diagnostic colors (default: auto)
  --unicode auto|always|never        Configure diagnostic Unicode output (default: auto)
  --diagnostic-width N               Set diagnostic output width (default: 100)
  --diagnostic-format human|short    Configure diagnostic output format (default: human)
  --warnings default|always|never|deny
                                      Configure compiler warning diagnostics (default: default)
  --trace                            Enable compact compiler tracing
  --standard-json                    Read Solcore Standard JSON from stdin
  -h, --help                         Show this help text
  -V, --version                      Show version information

Std root resolution order:
  --std-root, SOLCORE_STD, <current executable directory>/std, dev checkout std
"
    )
}

pub(crate) fn prove_help_text(program: &str) -> String {
    format!(
        "\
Usage: {program} prove [OPTIONS]

Generate SAIL documents and Lean loaders in the proof directory's .solcore folder,
then build and check the proofs. A project's folder also gets a copy of
<std root>/proofs as StdProofs, which provides SolStd.Std. The project's
lakefile requires it.

Lake builds the default targets, every proof file, the loaders and the copy
of std's proofs. Each file must belong to a library, even if nothing imports
it. Proof files are the .lean files in the proof directory outside .lake and
.solcore, excluding the lakefile.

After the build, the checker replays the project's modules and loaders
through Lean's kernel and checks every theorem in them. The run fails if
a theorem depends on an axiom other than propext, Classical.choice or
Quot.sound. A run in std checks std's own modules and loader.

The Lean library is in lean/ beside the selected std directory. The driver
passes its absolute path to Lake and checks it against lake-manifest.json.

Options:
  --manifest-path PATH   Use PATH instead of searching for solcore.toml from the current directory up
  --std-root DIR        Set the std library root
  --no-build            Write the files without running Lake or the proof check
  -h, --help            Show this help text
  -V, --version         Show version information
"
    )
}
