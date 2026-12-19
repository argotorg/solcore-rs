//! The object sidecar that `--emit-sail-objects` writes beside the SAIL documents.
//!
//! For each contract of the entry module it gives what a proof environment needs
//! to run the contract's creation and runtime sections as linked code: the exact
//! bytes, the extents that `datasize` and `dataoffset` resolve to, the sites of
//! the immutables and of the linked libraries. The bytes come from solc, which
//! assembles each contract's Yul object; nothing is written unless every contract
//! assembles and passes the checks below. The format (`solcore.sail-objects/1`)
//! is described with the SAIL format in `specialize`'s `sail` module.

use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    path::PathBuf,
    process::{Command, Stdio},
};

use serde_json::{Map, Value};
use yul::ast::{Expr, Inner, Literal, Object, Stmt};

use crate::{args::Args, db::DriverDb};

pub(crate) const FILE_NAME: &str = "sail-objects.json";
const FORMAT: &str = "solcore.sail-objects/1";
/// The EVM version solc assembles for; the Sonatina backend and the E2E
/// fixtures target the same.
const EVM_VERSION: &str = "osaka";
const ADDRESS_WIDTH: usize = 20;
const WORD_WIDTH: usize = 32;
/// The byte solc's assembler writes between a section's code and its children.
const INVALID: u8 = 0xfe;

/// Assembles every contract object of `program` and gives the sidecar's text.
pub(crate) fn sidecar(
    db: &DriverDb,
    program: &hull::Program<'_>,
    entry_path: &[String],
    documents: &[specialize::SailDocument],
    args: &Args,
) -> Result<String, String> {
    let solc = Solc::locate(args.solc.clone())?;
    let main = documents
        .iter()
        .find(|document| document.library == "main")
        .ok_or("no SAIL document was written for the main library")?;
    let rows = contract_rows(main)?;
    let translated = yul::translate_hull_program(db, program)
        .map_err(|err| format!("Yul translation failed: {err}"))?;
    let bindings = args
        .link_libraries
        .iter()
        .cloned()
        .collect::<BTreeMap<_, _>>();
    let mut spelled = BTreeSet::new();
    let mut contracts = Vec::new();
    // Hull has one object per contract; the Yul translation of a program
    // without one adds an object of its own, which is no contract.
    for name in program.objects.iter().map(|object| object.name.as_str()) {
        let object = translated
            .objects
            .iter()
            .find(|object| object.name.as_str() == name)
            .ok_or_else(|| format!("the Yul translation has no object `{name}`"))?;
        let yul = yul::render_hull_program_object(db, program, Some(name))
            .map_err(|err| format!("Yul translation failed: {err}"))?;
        let contract = Contract::new(object, entry_path, &rows, main)?;
        contracts.push(contract.write(&solc, &yul, &bindings, &mut spelled)?);
    }
    if let Some(unused) = bindings.keys().find(|name| !spelled.contains(*name)) {
        return Err(format!(
            "--link-library binds `{unused}`, which no contract's `linkersymbol` spells"
        ));
    }
    let sidecar = object(vec![
        ("format", Value::from(FORMAT)),
        (
            "compiler",
            Value::from(format!("solcore-rs {}", env!("CARGO_PKG_VERSION"))),
        ),
        ("contracts", Value::Array(contracts)),
    ]);
    let mut text = serde_json::to_string_pretty(&sidecar).map_err(|err| err.to_string())?;
    text.push('\n');
    Ok(text)
}

/// A JSON object whose members are inserted in name order, so that the text is
/// the same whether or not `serde_json` keeps insertion order.
fn object(mut members: Vec<(&str, Value)>) -> Value {
    members.sort_by(|left, right| left.0.cmp(right.0));
    Value::Object(
        members
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect::<Map<_, _>>(),
    )
}

/// The main document's contract rows by qualified name: the deploy and runtime
/// functions as the row names them.
fn contract_rows(
    main: &specialize::SailDocument,
) -> Result<BTreeMap<String, (Value, Value)>, String> {
    let document: Value = serde_json::from_str(&main.text)
        .map_err(|err| format!("cannot read the main SAIL document: {err}"))?;
    let mut rows = BTreeMap::new();
    for row in document["contracts"].as_array().into_iter().flatten() {
        let Some(name) = row["name"].as_str() else {
            return Err("a contract row of the main SAIL document has no name".to_owned());
        };
        rows.insert(
            name.to_owned(),
            (row["deploy"].clone(), row["runtime"].clone()),
        );
    }
    Ok(rows)
}

/// One contract: its deployment object, its runtime object and its SAIL row.
struct Contract<'a> {
    deploy: &'a Object,
    runtime: &'a Object,
    name: String,
    row: (Value, Value),
    document: Value,
}

impl<'a> Contract<'a> {
    fn new(
        deploy: &'a Object,
        entry_path: &[String],
        rows: &BTreeMap<String, (Value, Value)>,
        main: &specialize::SailDocument,
    ) -> Result<Self, String> {
        let runtime = match deploy.inners.as_slice() {
            [Inner::Object(runtime)] if runtime.inners.is_empty() => runtime,
            _ => {
                return Err(format!(
                    "Yul object `{}` is not a deployment object with exactly one runtime object \
                     and no data",
                    deploy.name
                ));
            }
        };
        let name = format!("main:{}.{}", entry_path.join("."), runtime.name);
        let row = rows.get(&name).cloned().ok_or_else(|| {
            format!(
                "the main SAIL document has no contract row `{name}` for Yul object `{}`",
                deploy.name
            )
        })?;
        Ok(Self {
            deploy,
            runtime,
            name,
            row,
            document: object(vec![
                ("library", Value::from(main.library.as_str())),
                ("hash", Value::from(main.hash.as_str())),
            ]),
        })
    }

    fn write(
        self,
        solc: &Solc,
        yul: &str,
        bindings: &BTreeMap<String, [u8; ADDRESS_WIDTH]>,
        spelled: &mut BTreeSet<String>,
    ) -> Result<Value, String> {
        let (deploy, runtime_object) = (self.deploy, self.runtime);
        let deploy_name = deploy.name.as_str();
        let runtime_name = runtime_object.name.as_str();
        let creation_literals = Literals::of(&deploy.code.stmts);
        let runtime_literals = Literals::of(&runtime_object.code.stmts);
        if let Some(key) = creation_literals.loads.first() {
            return Err(format!(
                "`loadimmutable(\"{key}\")` in creation object `{deploy_name}`: solc reports no \
                 immutable sites for a creation section"
            ));
        }
        if let Some(key) = runtime_literals.sets.first() {
            return Err(format!(
                "`setimmutable(_, \"{key}\", _)` in runtime object `{runtime_name}`: it embeds \
                 no template to patch"
            ));
        }
        let identifiers = identifiers(creation_literals.links.union(&runtime_literals.links))?;
        spelled.extend(identifiers.values().cloned());

        let source = format!("{deploy_name}.yul");
        let unlinked = solc.assemble(&source, yul, deploy_name, &BTreeMap::new())?;
        let mut libraries = BTreeMap::<String, BTreeMap<String, String>>::new();
        let mut bound = BTreeMap::new();
        for reference in unlinked
            .creation
            .links
            .iter()
            .chain(&unlinked.runtime.links)
        {
            let identifier = identifiers.get(&reference.pair).ok_or_else(|| {
                format!(
                    "solc reports a library reference `{}:{}` that no `linkersymbol` spells",
                    reference.pair.0, reference.pair.1
                )
            })?;
            if let Some(address) = bindings.get(identifier) {
                libraries
                    .entry(reference.pair.0.clone())
                    .or_default()
                    .insert(reference.pair.1.clone(), hex_address(address));
                bound.insert(reference.pair.clone(), *address);
            }
        }
        let linked = if libraries.is_empty() {
            unlinked.clone()
        } else {
            solc.assemble(&source, yul, deploy_name, &libraries)?
        };
        if linked.immutables != unlinked.immutables {
            return Err(format!(
                "solc reports other immutable sites for `{deploy_name}` once its libraries are bound"
            ));
        }
        let creation = linked_bytes(&unlinked.creation, &linked.creation, &bound)
            .map_err(|err| format!("creation object `{deploy_name}`: {err}"))?;
        let runtime = linked_bytes(&unlinked.runtime, &linked.runtime, &bound)
            .map_err(|err| format!("runtime object `{runtime_name}`: {err}"))?;

        // solc's assembler lays a section out as its code, the invalid byte and
        // then each child that `dataoffset` names; a deployment object has one.
        let offset = creation
            .len()
            .checked_sub(runtime.len() + 1)
            .filter(|&separator| creation[separator] == INVALID)
            .map(|separator| separator + 1)
            .filter(|&offset| creation[offset..] == runtime[..])
            .ok_or_else(|| {
                format!(
                    "runtime object `{runtime_name}` is not the last {} bytes of creation object \
                     `{deploy_name}` after the invalid byte",
                    runtime.len()
                )
            })?;
        for reference in &unlinked.runtime.links {
            let in_creation = unlinked
                .creation
                .links
                .iter()
                .find(|outer| outer.pair == reference.pair);
            if !reference
                .sites
                .iter()
                .all(|site| in_creation.is_some_and(|outer| outer.sites.contains(&(site + offset))))
            {
                return Err(format!(
                    "the library sites of `{runtime_name}` are not those of `{deploy_name}` \
                     at offset {offset}"
                ));
            }
        }
        for (key, sites) in &unlinked.immutables {
            if let Some(site) = sites
                .iter()
                .find(|&&site| site + WORD_WIDTH > runtime.len())
            {
                return Err(format!(
                    "immutable `{key}` has a site at {site} outside the {} bytes of `{runtime_name}`",
                    runtime.len()
                ));
            }
        }

        let backend = solc.backend();
        let template_sites = |keys: &BTreeSet<String>| {
            keys.iter()
                .chain(unlinked.immutables.keys())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|key| {
                    object(vec![
                        ("key", Value::from(key.as_str())),
                        (
                            "sites",
                            Value::from(unlinked.immutables.get(key).cloned().unwrap_or_default()),
                        ),
                    ])
                })
                .collect::<Vec<_>>()
        };
        let links = |references: &[LinkReference], literals: &BTreeSet<String>| {
            let mut sites = literals
                .iter()
                .map(|identifier| (identifier.clone(), Vec::new()))
                .collect::<BTreeMap<_, _>>();
            for reference in references {
                sites
                    .entry(identifiers[&reference.pair].clone())
                    .or_default()
                    .extend(reference.sites.iter().copied());
            }
            sites
                .into_iter()
                .map(|(identifier, sites)| {
                    let address = bindings
                        .get(&identifier)
                        .map_or(Value::Null, |address| Value::from(hex_address(address)));
                    object(vec![
                        ("name", Value::from(identifier)),
                        ("address", address),
                        ("sites", Value::from(sites)),
                    ])
                })
                .collect::<Vec<_>>()
        };
        let creation_section = object(vec![
            ("backend", backend.clone()),
            ("path", Value::from(vec![deploy_name])),
            ("bytes", Value::from(hex(&creation))),
            (
                "extents",
                Value::Array(vec![
                    extent("self", deploy_name, 0, creation.len()),
                    extent("object", runtime_name, offset, runtime.len()),
                ]),
            ),
            ("data", Value::Array(Vec::new())),
            ("template", Value::from(runtime_name)),
            (
                "patches",
                Value::Array(template_sites(&creation_literals.sets)),
            ),
            ("immutables", Value::Array(Vec::new())),
            (
                "links",
                Value::Array(links(
                    &unlinked.creation.links,
                    &creation_literals
                        .links
                        .union(&runtime_literals.links)
                        .cloned()
                        .collect(),
                )),
            ),
        ]);
        let runtime_section = object(vec![
            ("backend", backend),
            ("path", Value::from(vec![deploy_name, runtime_name])),
            ("bytes", Value::from(hex(&runtime))),
            (
                "extents",
                Value::Array(vec![extent("self", runtime_name, 0, runtime.len())]),
            ),
            ("data", Value::Array(Vec::new())),
            ("template", Value::Null),
            ("patches", Value::Array(Vec::new())),
            (
                "immutables",
                Value::Array(template_sites(&runtime_literals.loads)),
            ),
            (
                "links",
                Value::Array(links(&unlinked.runtime.links, &runtime_literals.links)),
            ),
        ]);
        Ok(object(vec![
            ("document", self.document),
            ("contract", Value::from(self.name)),
            ("deploy", self.row.0),
            ("runtime", self.row.1),
            (
                "sections",
                object(vec![
                    ("creation", creation_section),
                    ("runtime", runtime_section),
                ]),
            ),
        ]))
    }
}

fn extent(kind: &str, name: &str, offset: usize, size: usize) -> Value {
    object(vec![
        ("kind", Value::from(kind)),
        ("name", Value::from(name)),
        ("offset", Value::from(offset)),
        ("size", Value::from(size)),
    ])
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn hex_address(address: &[u8; ADDRESS_WIDTH]) -> String {
    format!("0x{}", hex(address))
}

/// The string literals of the object builtins in one section's code.
#[derive(Default)]
struct Literals {
    /// `setimmutable`'s keys.
    sets: BTreeSet<String>,
    /// `loadimmutable`'s keys.
    loads: BTreeSet<String>,
    /// `linkersymbol`'s identifiers.
    links: BTreeSet<String>,
}

impl Literals {
    fn of(stmts: &[Stmt]) -> Self {
        let mut literals = Self::default();
        literals.stmts(stmts);
        literals
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            self.stmt(stmt);
        }
    }

    fn stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Block(body) | Stmt::Function { body, .. } => self.stmts(body),
            Stmt::Let { init, .. } => {
                if let Some(init) = init {
                    self.expr(init);
                }
            }
            Stmt::Assign { value, .. } | Stmt::Expr(value) => self.expr(value),
            Stmt::If { cond, body } => {
                self.expr(cond);
                self.stmts(body);
            }
            Stmt::Switch {
                expr,
                cases,
                default,
            } => {
                self.expr(expr);
                for case in cases {
                    self.stmts(&case.body);
                }
                if let Some(default) = default {
                    self.stmts(default);
                }
            }
            Stmt::For {
                init,
                cond,
                post,
                body,
            } => {
                self.stmts(init);
                self.expr(cond);
                self.stmts(post);
                self.stmts(body);
            }
            Stmt::Break | Stmt::Continue | Stmt::Leave | Stmt::Comment(_) => {}
        }
    }

    fn expr(&mut self, expr: &Expr) {
        let Expr::Call { name, args } = expr else {
            return;
        };
        match (name.as_str(), args.as_slice()) {
            ("setimmutable", [_, Expr::Lit(Literal::String(key)), _]) => {
                self.sets.insert(key.clone());
            }
            ("loadimmutable", [Expr::Lit(Literal::String(key))]) => {
                self.loads.insert(key.clone());
            }
            ("linkersymbol", [Expr::Lit(Literal::String(identifier))]) => {
                self.links.insert(identifier.clone());
            }
            _ => {}
        }
        for arg in args {
            self.expr(arg);
        }
    }
}

/// Each library identifier under the source and name solc reports it by: the
/// identifier split at its last colon, or no source without a colon.
fn identifiers<'a>(
    spelled: impl Iterator<Item = &'a String>,
) -> Result<BTreeMap<(String, String), String>, String> {
    let mut identifiers = BTreeMap::new();
    for identifier in spelled {
        let pair = match identifier.rsplit_once(':') {
            Some((source, name)) => (source.to_owned(), name.to_owned()),
            None => (String::new(), identifier.clone()),
        };
        if let Some(other) = identifiers.insert(pair, identifier.clone()) {
            return Err(format!(
                "`linkersymbol(\"{other}\")` and `linkersymbol(\"{identifier}\")` name the same \
                 library in solc's link references"
            ));
        }
    }
    Ok(identifiers)
}

/// Fills the 20-byte holes of the libraries left unbound with zeros, after
/// checking that binding changed exactly the holes of the libraries bound.
fn linked_bytes(
    unlinked: &Code,
    linked: &Code,
    bound: &BTreeMap<(String, String), [u8; ADDRESS_WIDTH]>,
) -> Result<Vec<u8>, String> {
    let (before, holes) = decode(&unlinked.object)?;
    let (after, left) = decode(&linked.object)?;
    let sites = |references: &[LinkReference]| {
        references
            .iter()
            .flat_map(|reference| reference.sites.iter().copied())
            .collect::<BTreeSet<_>>()
    };
    if holes != sites(&unlinked.links) || left != sites(&linked.links) {
        return Err("solc's placeholders differ from its library references".to_owned());
    }
    if linked
        .links
        .iter()
        .any(|reference| bound.contains_key(&reference.pair))
        || before.len() != after.len()
    {
        return Err("solc did not bind the libraries given".to_owned());
    }
    let mut expected = before;
    for reference in &unlinked.links {
        if let Some(address) = bound.get(&reference.pair) {
            for &site in &reference.sites {
                expected[site..site + ADDRESS_WIDTH].copy_from_slice(address);
            }
        }
    }
    if expected != after {
        return Err("binding the libraries changed bytes outside their sites".to_owned());
    }
    Ok(after)
}

/// Decodes solc's hexadecimal object; a library placeholder `__$…$__` stands
/// for 20 bytes, which become zeros. Gives the bytes and the placeholders' offsets.
fn decode(object: &str) -> Result<(Vec<u8>, BTreeSet<usize>), String> {
    let text = object.as_bytes();
    let mut bytes = Vec::with_capacity(text.len() / 2);
    let mut holes = BTreeSet::new();
    let mut index = 0;
    while index < text.len() {
        if text[index..].starts_with(b"__") {
            let placeholder = text
                .get(index..index + 2 * ADDRESS_WIDTH)
                .filter(|placeholder| {
                    placeholder.starts_with(b"__$") && placeholder.ends_with(b"$__")
                })
                .ok_or("solc's object has a malformed library placeholder")?;
            debug_assert_eq!(placeholder.len(), 2 * ADDRESS_WIDTH);
            holes.insert(bytes.len());
            bytes.extend([0; ADDRESS_WIDTH]);
            index += 2 * ADDRESS_WIDTH;
            continue;
        }
        let byte = text
            .get(index..index + 2)
            .and_then(|pair| std::str::from_utf8(pair).ok())
            .and_then(|pair| u8::from_str_radix(pair, 16).ok())
            .ok_or("solc's object is not hexadecimal")?;
        bytes.push(byte);
        index += 2;
    }
    Ok((bytes, holes))
}

/// The solc that assembles the Yul objects, and its version.
struct Solc {
    path: PathBuf,
    version: String,
}

/// One assembled section as solc reports it.
#[derive(Clone)]
struct Code {
    object: String,
    links: Vec<LinkReference>,
}

#[derive(Clone)]
struct LinkReference {
    /// The source and name solc reports.
    pair: (String, String),
    sites: Vec<usize>,
}

#[derive(Clone)]
struct Assembled {
    creation: Code,
    runtime: Code,
    /// The runtime section's immutable sites per key, in solc's order.
    immutables: BTreeMap<String, Vec<usize>>,
}

impl Solc {
    /// `--solc`, else `SOLC`, else `solc` from `PATH`; it must answer `--version`.
    fn locate(path: Option<PathBuf>) -> Result<Self, String> {
        let path = path
            .or_else(|| env::var_os("SOLC").map(PathBuf::from))
            .unwrap_or_else(|| PathBuf::from("solc"));
        let missing = |reason: String| {
            format!(
                "--emit-sail-objects assembles the Yul objects with solc, and `{}` {reason}; \
                 give one with --solc PATH or SOLC",
                path.display()
            )
        };
        let output = Command::new(&path)
            .arg("--version")
            .output()
            .map_err(|err| missing(format!("cannot run: {err}")))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let version = stdout
            .lines()
            .find_map(|line| line.strip_prefix("Version: "))
            .filter(|_| output.status.success())
            .ok_or_else(|| missing("gives no version".to_owned()))?;
        Ok(Self {
            version: version.trim().to_owned(),
            path,
        })
    }

    fn settings() -> Value {
        object(vec![
            ("evmVersion", Value::from(EVM_VERSION)),
            ("optimizer", object(vec![("enabled", Value::from(true))])),
        ])
    }

    fn backend(&self) -> Value {
        object(vec![
            ("name", Value::from("yul")),
            ("assembler", Value::from("solc")),
            ("revision", Value::from(self.version.as_str())),
            ("settings", Self::settings()),
        ])
    }

    /// Runs solc's standard JSON interface on one Yul object.
    fn assemble(
        &self,
        source: &str,
        yul: &str,
        object_name: &str,
        libraries: &BTreeMap<String, BTreeMap<String, String>>,
    ) -> Result<Assembled, String> {
        let mut settings = Self::settings();
        settings["libraries"] = serde_json::to_value(libraries).map_err(|err| err.to_string())?;
        settings["outputSelection"] = serde_json::json!({
            "*": {"*": [
                "evm.bytecode.object",
                "evm.bytecode.linkReferences",
                "evm.deployedBytecode.object",
                "evm.deployedBytecode.linkReferences",
                "evm.deployedBytecode.immutableReferences",
            ]},
        });
        let mut sources = Map::new();
        sources.insert(source.to_owned(), serde_json::json!({ "content": yul }));
        let request = serde_json::json!({
            "language": "Yul",
            "sources": sources,
            "settings": settings,
        });
        let failed = |reason: String| format!("solc `{}` {reason}", self.path.display());
        let mut child = Command::new(&self.path)
            .arg("--standard-json")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|err| failed(format!("cannot run: {err}")))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| failed("has no input".to_owned()))?;
        let written = serde_json::to_writer(stdin, &request);
        let output = child
            .wait_with_output()
            .map_err(|err| failed(format!("did not finish: {err}")))?;
        written.map_err(|err| failed(format!("did not take its input: {err}")))?;
        if !output.status.success() {
            return Err(failed(format!(
                "exited with {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        let response: Value = serde_json::from_slice(&output.stdout)
            .map_err(|err| failed(format!("gave no JSON: {err}")))?;
        let errors = response["errors"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|error| error["severity"] == "error")
            .map(|error| {
                error["formattedMessage"]
                    .as_str()
                    .or(error["message"].as_str())
                    .unwrap_or("an error without a message")
                    .trim_end()
                    .to_owned()
            })
            .collect::<Vec<_>>();
        if !errors.is_empty() {
            return Err(failed(format!(
                "refused `{object_name}`:\n{}",
                errors.join("\n")
            )));
        }
        let evm = &response["contracts"][source][object_name]["evm"];
        let code = |section: &str| -> Result<Code, String> {
            let object = evm[section]["object"]
                .as_str()
                .filter(|object| !object.is_empty())
                .ok_or_else(|| failed(format!("gave no {section} for `{object_name}`")))?;
            Ok(Code {
                object: object.to_owned(),
                links: link_references(&evm[section]["linkReferences"])
                    .map_err(|err| failed(format!("{err} in the {section} of `{object_name}`")))?,
            })
        };
        let mut immutables = BTreeMap::new();
        for (key, references) in evm["deployedBytecode"]["immutableReferences"]
            .as_object()
            .into_iter()
            .flatten()
        {
            immutables.insert(
                key.clone(),
                sites(references, WORD_WIDTH)
                    .map_err(|err| failed(format!("{err} for immutable `{key}`")))?,
            );
        }
        Ok(Assembled {
            creation: code("bytecode")?,
            runtime: code("deployedBytecode")?,
            immutables,
        })
    }
}

fn link_references(value: &Value) -> Result<Vec<LinkReference>, String> {
    let mut references = Vec::new();
    for (source, names) in value.as_object().into_iter().flatten() {
        for (name, sites_value) in names.as_object().into_iter().flatten() {
            references.push(LinkReference {
                pair: (source.clone(), name.clone()),
                sites: sites(sites_value, ADDRESS_WIDTH)?,
            });
        }
    }
    Ok(references)
}

/// The starts of solc's `{start, length}` references, each `width` bytes long.
fn sites(value: &Value, width: usize) -> Result<Vec<usize>, String> {
    value
        .as_array()
        .ok_or("a malformed reference list")?
        .iter()
        .map(|reference| {
            let start = reference["start"].as_u64();
            let length = reference["length"].as_u64();
            match (start, length) {
                (Some(start), Some(length)) if length == width as u64 => {
                    usize::try_from(start).map_err(|err| err.to_string())
                }
                _ => Err(format!("a reference that is not {width} bytes long")),
            }
        })
        .collect()
}
