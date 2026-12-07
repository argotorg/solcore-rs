//! Source attribution and contract storage fields for Sonatina bytecode shared by
//! native and browser callers.

mod calls;
mod locals;
mod stack;
mod storage;
#[cfg(test)]
mod test_support;
mod types;

use std::collections::BTreeMap;

use ethdebug::{Compilation, Context, Environment, Program, Range, Source, Template, TypeDesc};
use hull::origin::{GeneratedReason, ResolvedOrigin, SourceCatalog, SourceTable};
use serde_json::Value;

use crate::{CompiledObject, CompiledSection, PcRange};
use types::{Env, TypeTable};

// The source language controls how a debugger interprets the accompanying text.
const LANGUAGE: &str = "Core Solidity";

// The `language` of a synthetic generated source. The schema requires the field
// and describes it as the language that the contents are written in. The contents
// of a generated source are a label of the reason, in no language, and not Core
// Solidity, so a debugger must not read them as such: `text` is plain text.
const GENERATED_LANGUAGE: &str = "text";

/// The types and pointer templates that the programs of one compilation refer
/// to. Programs name every type by id, so the ids mean something only together
/// with the table that [`program_json`] filled; write the resources document
/// from it after the last program.
#[derive(Default)]
pub struct Resources<'db> {
    types: TypeTable<'db>,
    templates: BTreeMap<String, Template>,
    missing: Option<Vec<Missing>>,
}

/// A parameter or local that is in scope at an opcode of a runtime program and
/// has no pointer (neither stack nor virtual) there, or an opcode at which no
/// parameter or local is listed, with the reason. Recorded only after
/// [`Resources::explain`], for the tests that measure how much is missing; it
/// does not change the output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Missing {
    pub contract: String,
    /// The offset of the opcode in the runtime code.
    pub pc: u32,
    /// The binding that has no pointer; `None` when the opcode lists no
    /// binding at all.
    pub binding: Option<Binding>,
    pub reason: &'static str,
}

/// A parameter or local that a [`Missing`] record names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    pub identifier: String,
    /// Source id, offset and length of the declaring identifier.
    pub declaration: Option<(u32, u32, u32)>,
}

impl<'db> Resources<'db> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Starts recording [`Missing`] facts for the runtime programs written from
    /// now on.
    pub fn explain(&mut self) {
        self.missing.get_or_insert_with(Vec::new);
    }

    /// What was recorded since [`Self::explain`].
    pub fn missing(&self) -> &[Missing] {
        self.missing.as_deref().unwrap_or(&[])
    }

    /// The type descriptions; entry `n` is the type `t<n>`.
    pub fn types(&self) -> &[TypeDesc] {
        self.types.descriptions()
    }

    /// The pointer templates by name.
    pub fn templates(&self) -> Vec<(String, Template)> {
        self.templates
            .iter()
            .map(|(name, template)| (name.clone(), template.clone()))
            .collect()
    }

    /// The `info/resources` document.
    pub fn json(&self, compilation: &Compilation<'_>) -> Value {
        ethdebug::resources_json(compilation, self.types(), &self.templates())
    }

    fn add_template(&mut self, name: String, template: Template) {
        self.templates.entry(name).or_insert(template);
    }
}

/// Encode ABI-independent instruction locations for a compiled object section.
///
/// With `resources`, the runtime program of a contract also lists the contract's
/// storage fields, in the program-level context and after every instruction, and
/// the parameters and local variables in scope after each instruction (see
/// `locals`). The types and templates they need are added to `resources`.
/// Without it the program has no variables and no type ids.
pub fn program_json<'db>(
    db: &'db dyn hir_ty::Db,
    table: &SourceTable,
    program: &hull::Program<'db>,
    object: &CompiledObject,
    environment: Environment,
    compilation: &Compilation<'_>,
    resources: Option<&mut Resources<'db>>,
) -> Result<Value, String> {
    let section = match environment {
        Environment::Create => &object.init,
        Environment::Call => object.runtime.as_ref().ok_or("missing runtime section")?,
    };
    let code = section
        .code_len
        .and_then(|len| section.bytes.get(..len as usize))
        .ok_or_else(|| format!("`{}` has no code region", object.contract))?;
    let ranges = ranges(table, section, compilation.sources)?;
    let calls = calls::calls(&|url| table.id(url), section, code)?;

    // The create program has no variables. The runtime program lists the
    // contract's fields and, after each opcode, the parameters and locals in
    // scope there.
    let mut lists = Vec::new();
    let mut program_variables = None;
    let mut variables_at = Vec::new();
    if let (Environment::Call, Some(resources)) = (environment, resources) {
        let facts = program.debug.contracts.get(&object.contract);
        let facts = facts.map_or(&[][..], Vec::as_slice);
        let env = Env { db, sources: table };
        let fields = storage::fields(&env, resources, &object.contract, facts);
        lists = vec![fields.per_instruction, fields.program];
        if !lists[1].is_empty() {
            program_variables = Some(1);
        }
        let recorded = resources.missing().len();
        variables_at = locals::per_opcode(
            &env,
            resources,
            &program.debug.binders,
            code,
            section,
            &mut lists,
            0,
        );
        if let Some(missing) = &mut resources.missing {
            for record in &mut missing[recorded..] {
                record.contract = object.contract.clone();
            }
        }
    }
    let program = Program {
        contract: &object.contract,
        definition: definition(db, table, program, object)?,
        environment,
        compilation_id: compilation.id,
        code,
        ranges: &ranges,
        program_variables,
        variables_at: &variables_at,
        variable_lists: &lists,
        functions: &calls.functions,
        calls_at: &calls.calls_at,
    };
    ethdebug::program_json(&program, compilation.sources)
        .map_err(|err| format!("ethdebug program of `{}`: {err}", object.contract))
}

/// The catalog's files with their text, loaded only for compilation output.
pub fn sources<'a>(
    db: &'a dyn hir::Db,
    catalog: &'a SourceCatalog<'_>,
) -> Result<Vec<Source<'a>>, String> {
    catalog
        .entries()
        .map(|(id, path, file)| {
            let contents = file
                .content(db)
                .as_deref()
                .ok_or_else(|| format!("source file `{path}` has no text"))?;
            Ok(Source {
                id,
                path,
                contents,
                language: LANGUAGE,
            })
        })
        .collect()
}

/// Prefix of synthetic compiler-generated source paths in `compilation.sources`.
pub const GENERATED_SOURCE_PREFIX: &str = "solcore:generated/";

fn generated_source_info(reason: GeneratedReason) -> (&'static str, &'static str) {
    match reason {
        GeneratedReason::Entry => ("solcore:generated/entry", "generated: entry"),
        GeneratedReason::StorageHelper => (
            "solcore:generated/storage-helper",
            "generated: storage-helper",
        ),
        GeneratedReason::Derived => ("solcore:generated/derived", "generated: derived"),
        GeneratedReason::Literal => ("solcore:generated/literal", "generated: literal"),
        GeneratedReason::FunctionChoice => (
            "solcore:generated/function-choice",
            "generated: function-choice",
        ),
    }
}

/// Appends one synthetic source entry to `sources` for each [`GeneratedReason`]
/// referenced by any byte map in `objects`, in [`GeneratedReason::ALL`] order.
pub fn append_generated_sources(
    table: &SourceTable,
    objects: &[CompiledObject],
    sources: &mut Vec<Source<'_>>,
) -> Result<(), String> {
    let mut used = [false; GeneratedReason::ALL.len()];
    for object in objects {
        let sections = std::iter::once(&object.init).chain(object.runtime.iter());
        for section in sections {
            for range in &section.map {
                if let Attribution::Generated(reason) = classify(table, range)?
                    && let Some(idx) = GeneratedReason::ALL.iter().position(|r| *r == reason)
                {
                    used[idx] = true;
                }
            }
        }
    }
    let mut next_id = sources
        .iter()
        .map(|source| source.id + 1)
        .max()
        .unwrap_or(0);
    for (reason, is_used) in GeneratedReason::ALL.into_iter().zip(used) {
        if is_used {
            let (path, contents) = generated_source_info(reason);
            sources.push(Source {
                id: next_id,
                path,
                contents,
                language: GENERATED_LANGUAGE,
            });
            next_id += 1;
        }
    }
    Ok(())
}

/// What the byte map says about a range of code bytes.
pub enum Attribution {
    /// No origin, for Sonatina's reason.
    Unmapped(&'static str),
    /// Code the compiler made, for this reason.
    Generated(GeneratedReason),
    /// Text of the source file with this id in the program's source table.
    Source { file: u32, origin: ResolvedOrigin },
}

/// Reads the origin stamp of a range of the byte map. A stamp that is not an
/// origin, or that names a file the source table lacks, is an error.
pub fn classify(table: &SourceTable, range: &PcRange) -> Result<Attribution, String> {
    let stamp = match &range.origin {
        Ok(stamp) => stamp,
        Err(reason) => return Ok(Attribution::Unmapped(reason)),
    };
    let origin = ResolvedOrigin::parse(stamp).map_err(|err| {
        format!(
            "bytes {}..{} have an unreadable origin: {err}",
            range.start, range.end
        )
    })?;
    let Some(file) = table.id(&origin.url) else {
        return Err(format!(
            "bytes {}..{} are attributed to `{}`, which is not a source of the program",
            range.start, range.end, origin.url
        ));
    };
    Ok(match origin.generated {
        Some(reason) => Attribution::Generated(reason),
        None => Attribution::Source { file, origin },
    })
}

/// Source range of a declared contract or the synthetic standalone program.
fn definition(
    db: &dyn hir::Db,
    table: &SourceTable,
    program: &hull::Program<'_>,
    object: &CompiledObject,
) -> Result<(u32, u32, u32), String> {
    let span = if program.objects.is_empty() {
        if let Some(entry) = program.entry_points.first() {
            program
                .functions
                .iter()
                .find(|function| function.name == *entry)
                .ok_or_else(|| format!("the program has no entry function `{entry}`"))?
                .span
        } else {
            program.span
        }
    } else {
        program
            .objects
            .iter()
            .find(|hull_object| hull_object.name.as_str() == object.object)
            .map(|hull_object| hull_object.inners.first().unwrap_or(hull_object).span)
            .ok_or_else(|| format!("the program has no object `{}`", object.object))?
    };
    let location = span.resolve_to_absolute(db);
    let url = location.file.url(db).as_str();
    let source = table.id(url).ok_or_else(|| {
        format!(
            "`{}` is defined in `{}`, which is not a source of the program",
            object.contract, url
        )
    })?;
    let start = location.start.as_u32();
    Ok((source, start, location.end.as_u32() - start))
}

/// The ethdebug context of every range of the section's byte map.
fn ranges(
    table: &SourceTable,
    section: &CompiledSection,
    sources: &[Source<'_>],
) -> Result<Vec<Range>, String> {
    section
        .map
        .iter()
        .map(|range| {
            let context = match classify(table, range)? {
                Attribution::Unmapped(_) => Context::None,
                Attribution::Generated(reason) => {
                    let (path, _) = generated_source_info(reason);
                    let source = sources
                        .iter()
                        .find(|source| source.path == path)
                        .ok_or_else(|| {
                            format!("missing compiler-generated source `{path}` in compilation")
                        })?;
                    Context::Code {
                        source: source.id,
                        offset: 0,
                        length: source.contents.len() as u32,
                    }
                }
                Attribution::Source { file, origin } => Context::Code {
                    source: file,
                    offset: origin.start,
                    length: origin.end - origin.start,
                },
            };
            Ok(Range {
                start: range.start,
                end: range.end,
                context,
            })
        })
        .collect()
}
