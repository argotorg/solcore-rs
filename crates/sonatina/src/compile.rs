//! Hull to EVM bytecode through Sonatina, with a map from code bytes to origins.
//!
//! With debug info, lowering stamps every instruction a Hull statement made with
//! the encoded [`hull::origin::ResolvedOrigin`] of that statement. After optimization the
//! stamp of each surviving instruction is handed to Sonatina as its
//! post-optimization provenance, and Sonatina reports, for every range of code
//! bytes, either that provenance or the reason the range has none.
//!
//! At `OptLevel::O0` the provenance of an instruction also carries a
//! [`LocalsTag`]: which source bindings are visible before and after it, and a
//! role field that says whether it returns from its function or reverts the
//! transaction. Each follows the origin on a line of its own and is split off
//! again from the right in the byte map, so `PcRange::origin` is the origin
//! alone and the origin may contain any character. A return or revert that no
//! statement made has no origin: its provenance has an empty one, and its range
//! is unmapped like any other range without an origin.

use std::collections::{HashMap, HashSet};

use hir::Db as HirDb;
use hull::Program as HullProgram;
use sonatina_codegen::{
    EvmCompile,
    object::{FunctionStackPlan, ObjectArtifact, PcAttribution, PcMapUnit, SectionArtifact},
};
use sonatina_ir::{InstId, Module, module::FuncRef};

pub use sonatina_codegen::OptLevel;

use crate::{
    TranslationError,
    functions::FunctionInfo,
    locals::LocalsTag,
    lower::{self, DebugTags},
};

/// The tag of an instruction that lowering gave no locals tag.
const NO_TAG: &str = "-";

/// The role field of the provenance of an instruction that returns from its
/// function, of one that reverts, and of one that does neither.
const RETURNS: &str = "ret";
const REVERTS: &str = "rev";
const NO_ROLE: &str = "-";

/// The reason that a range has no origin when its provenance has only a role.
const NO_ORIGIN: &str = "missing_provenance";

/// Options of [`compile_hull_program`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileOptions {
    pub opt_level: OptLevel,
    /// Stamp the instructions with their origins and fill
    /// [`CompiledSection::map`] and [`CompiledSection::code_len`]. Never changes
    /// the emitted bytes.
    pub debug_info: bool,
}

/// The bytecode of one top-level Hull object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledObject {
    /// The Sonatina object name, which is the Hull object name.
    pub object: String,
    /// The contract name: the name of the Hull object's inner runtime object
    /// when there is one, else the object's own name.
    pub contract: String,
    pub init: CompiledSection,
    pub runtime: Option<CompiledSection>,
}

/// One section of an object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledSection {
    /// The whole section. The init section ends with the runtime code it embeds.
    pub bytes: Vec<u8>,
    /// Length of the executable code at the start of `bytes`. Sonatina reports
    /// it only with observability, so it is `None` without `debug_info`.
    pub code_len: Option<u32>,
    /// Covers `0..code_len` exactly, in order, without gaps or overlaps. Empty
    /// without `debug_info`.
    pub map: Vec<PcRange>,
    /// The operand stack that Sonatina planned for each machine instruction of
    /// each function, where it was asked to: with `debug_info` at
    /// `OptLevel::O0`. Empty otherwise. [`PcDebug::unit`] and
    /// [`PcDebug::machine_inst`] join a range to its record.
    pub stack_plans: Vec<FunctionStackPlan>,
    /// The functions whose code is in the section, with what the source calls
    /// them. Only with `debug_info` at `OptLevel::O0`, where the byte map marks
    /// the returns of each function; empty otherwise. A description of calls
    /// that has the entry of a function and not its returns would be wrong, so
    /// nothing describes a function above O0.
    pub functions: Vec<FunctionInfo>,
}

/// A range of code bytes and what it is attributed to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PcRange {
    pub start: u32,
    pub end: u32,
    /// `Ok` is the encoded origin of the statement the range came from (see
    /// `hull::origin::ResolvedOrigin::parse`); `Err` is Sonatina's reason for
    /// leaving the range unmapped.
    pub origin: Result<String, &'static str>,
    /// What the range says about the scope of the source bindings. Only with
    /// debug info.
    pub debug: PcDebug,
}

/// Where a range of code bytes is in the IR, and which source bindings were
/// visible around the IR instruction that made it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PcDebug {
    /// The name of the IR function.
    pub func: String,
    /// The IR block, by its index in the function.
    pub block: u32,
    /// The function (`FuncRef` number) whose code the range is, which is the
    /// key of its stack plan. `None` for code that belongs to no function.
    pub unit: Option<u32>,
    /// The machine instruction of that function that made the range. Its number
    /// is meaningful only together with `unit`.
    pub machine_inst: Option<u32>,
    /// Present only at `OptLevel::O0`, where instructions keep the identity they
    /// had at lowering, and only for an instruction that lowering tagged.
    pub tag: Option<LocalsTag>,
    /// The IR instruction that made the range returns from its function, so the
    /// `JUMP` of the range jumps back to the caller. Only at `OptLevel::O0`, and
    /// for every such instruction, whether or not it has an origin.
    pub is_return: bool,
    /// The IR instruction that made the range reverts the transaction, so the
    /// last opcode of the range is `REVERT`. Only at `OptLevel::O0`.
    pub is_revert: bool,
}

/// Compiles every top-level object of `program` to EVM bytecode.
///
/// With `debug_info`, each section of the result carries the byte map, and the
/// map is checked: its ranges must tile the code region exactly.
pub fn compile_hull_program<'db>(
    db: &'db dyn HirDb,
    program: &HullProgram<'db>,
    options: CompileOptions,
) -> Result<Vec<CompiledObject>, TranslationError> {
    let (module, tags) = lower::translate_hull_program_tagged(db, program, options.debug_info)?;
    compile_module(program, module, &tags, options)
}

fn compile_module(
    program: &HullProgram<'_>,
    module: Module,
    tags: &DebugTags,
    options: CompileOptions,
) -> Result<Vec<CompiledObject>, TranslationError> {
    let mut entry_blocks = HashMap::new();
    let mut compile = EvmCompile::new(module)
        .with_opt_level(options.opt_level)
        .with_observability(options.debug_info)
        // The plans say where values sit at each opcode. They are only wanted
        // where the tag says which values are the source bindings, and they are
        // taken without changing the code.
        .with_stack_plans(options.debug_info && options.opt_level == OptLevel::O0);
    if options.debug_info {
        let optimized = compile.optimize();
        let mut origins = optimized_origins(optimized);
        entry_blocks = entry_blocks_of(optimized);
        // At O0 no pass runs, so an instruction keeps the identity it had at
        // lowering and its tag still describes it. At other levels the origin
        // goes through unchanged.
        let tagged = options.opt_level == OptLevel::O0;
        compile.stamp_all_post_opt_provenance(|func, inst| {
            let returns = tagged && tags.is_return(func, inst.raw());
            let reverts = tagged && tags.is_revert(func, inst.raw());
            let origin = match origins.remove(&(func, inst.raw())) {
                Some(origin) => origin,
                // A return or revert that no statement made still says what it is.
                None if returns || reverts => String::new(),
                None => return None,
            };
            Some(if tagged {
                let tag = tags
                    .tag(func, inst.raw())
                    .map_or_else(|| NO_TAG.to_owned(), |tag| tag.encode());
                let role = match (returns, reverts) {
                    (true, _) => RETURNS,
                    (_, true) => REVERTS,
                    _ => NO_ROLE,
                };
                format!("{origin}\n{tag}\n{role}")
            } else {
                origin
            })
        });
    }
    let artifacts = compile.compile().map_err(|errors| {
        TranslationError::new(format!("EVM bytecode generation failed: {errors:?}"))
    })?;
    // Only at O0 does the byte map say which opcodes return, which a description
    // of calls needs together with the entries.
    let functions: Vec<FunctionInfo> = if options.opt_level == OptLevel::O0 {
        tags.functions
            .iter()
            .map(|function| FunctionInfo {
                entry_block: entry_blocks.get(&function.symbol).copied(),
                ..function.clone()
            })
            .collect()
    } else {
        Vec::new()
    };
    artifacts
        .into_iter()
        .map(|artifact| {
            compiled_object(
                program,
                artifact,
                &functions,
                options.debug_info,
                options.opt_level == OptLevel::O0,
            )
        })
        .collect()
}

/// Splits the provenance of a range into its origin, locals tag and role. The
/// tag and the role are one line each and come last, so the origin, whose URL
/// may contain any character, is what remains.
fn split_provenance(provenance: &str) -> Option<(&str, &str, &str)> {
    let (rest, role) = provenance.rsplit_once('\n')?;
    let (origin, tag) = rest.rsplit_once('\n')?;
    Some((origin, tag, role))
}

/// The IR block that each function is entered at, by the name of the function.
fn entry_blocks_of(module: &Module) -> HashMap<String, u32> {
    let mut entries = HashMap::new();
    for func in module.funcs() {
        let name = module.ctx.func_sig(func, |sig| sig.name().to_owned());
        let entry = module
            .func_store
            .view(func, |function| function.layout.entry_block());
        if let Some(entry) = entry {
            entries.insert(name, entry.0);
        }
    }
    entries
}

/// The origin stamped at lowering on each instruction that survived
/// optimization.
fn optimized_origins(module: &Module) -> HashMap<(FuncRef, InstId), String> {
    let mut origins = HashMap::new();
    for func in module.funcs() {
        module.func_store.view(func, |function| {
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    if let Some(origin) = function.inst_frontend_origin(inst) {
                        origins.insert((func, inst), origin.to_owned());
                    }
                }
            }
        });
    }
    origins
}

fn compiled_object(
    program: &HullProgram<'_>,
    artifact: ObjectArtifact,
    functions: &[FunctionInfo],
    debug_info: bool,
    tagged: bool,
) -> Result<CompiledObject, TranslationError> {
    let object = artifact.object.0.to_string();
    let contract = program
        .objects
        .iter()
        .find(|hull_object| hull_object.name.as_str() == object)
        .and_then(|hull_object| hull_object.inners.first())
        .map_or_else(|| object.clone(), |inner| inner.name.as_str().to_owned());
    let mut init = None;
    let mut runtime = None;
    for (name, section) in artifact.sections {
        match name.0.as_str() {
            "init" => {
                init = Some(compiled_section(
                    &object, "init", section, functions, debug_info, tagged,
                )?)
            }
            "runtime" => {
                runtime = Some(compiled_section(
                    &object, "runtime", section, functions, debug_info, tagged,
                )?);
            }
            _ => {}
        }
    }
    let init = init.ok_or_else(|| {
        TranslationError::new(format!("Sonatina object `{object}` has no init section"))
    })?;
    Ok(CompiledObject {
        object,
        contract,
        init,
        runtime,
    })
}

fn compiled_section(
    object: &str,
    name: &str,
    section: SectionArtifact,
    functions: &[FunctionInfo],
    debug_info: bool,
    tagged: bool,
) -> Result<CompiledSection, TranslationError> {
    if !debug_info {
        return Ok(CompiledSection {
            bytes: section.bytes,
            code_len: None,
            map: Vec::new(),
            stack_plans: Vec::new(),
            functions: Vec::new(),
        });
    }
    let observability = section.observability.as_ref().ok_or_else(|| {
        TranslationError::new(format!(
            "section `{name}` of object `{object}` has no observability data"
        ))
    })?;
    let mut entries: Vec<_> = observability.pc_map.iter().collect();
    entries.sort_by_key(|entry| (entry.pc_start, entry.pc_end));
    let map: Vec<PcRange> = entries
        .into_iter()
        .map(|entry| {
            let mut tag = None;
            let mut is_return = false;
            let mut is_revert = false;
            let origin = match &entry.attribution {
                PcAttribution::Mapped {
                    post_opt_provenance,
                    ..
                } if tagged => {
                    let Some((origin, text, role)) = split_provenance(post_opt_provenance) else {
                        return Err(TranslationError::new(format!(
                            "section `{name}` of object `{object}` has a range without a locals tag"
                        )));
                    };
                    if text != NO_TAG {
                        tag = Some(LocalsTag::parse(text).map_err(TranslationError::new)?);
                    }
                    is_return = role == RETURNS;
                    is_revert = role == REVERTS;
                    if origin.is_empty() {
                        Err(NO_ORIGIN)
                    } else {
                        Ok(origin.to_owned())
                    }
                }
                PcAttribution::Mapped {
                    post_opt_provenance,
                    ..
                } => Ok(post_opt_provenance.clone()),
                PcAttribution::Unmapped { reason, .. } => Err(reason.as_str()),
            };
            Ok(PcRange {
                start: entry.pc_start,
                end: entry.pc_end,
                origin,
                debug: PcDebug {
                    func: entry.func_name.clone(),
                    block: entry.block.0,
                    unit: match &entry.unit {
                        PcMapUnit::Function(func) => Some(func.as_u32()),
                        PcMapUnit::Synthetic { .. } => None,
                    },
                    machine_inst: match &entry.unit {
                        PcMapUnit::Function(_) => {
                            entry.attribution.machine_inst().map(|inst| inst.raw().0)
                        }
                        PcMapUnit::Synthetic { .. } => None,
                    },
                    tag,
                    is_return,
                    is_revert,
                },
            })
        })
        .collect::<Result<_, TranslationError>>()?;
    let accounted =
        u64::from(observability.mapped_code_bytes) + u64::from(observability.unmapped_code_bytes);
    check_conservation(&map, observability.code_bytes, accounted).map_err(|message| {
        TranslationError::new(format!(
            "byte map of section `{name}` of object `{object}`: {message}"
        ))
    })?;
    let symbols: HashSet<&str> = map.iter().map(|range| range.debug.func.as_str()).collect();
    let functions = functions
        .iter()
        .filter(|function| symbols.contains(function.symbol.as_str()))
        .cloned()
        .collect();
    Ok(CompiledSection {
        bytes: section.bytes,
        code_len: Some(observability.code_bytes),
        map,
        stack_plans: observability.stack_plans.clone(),
        functions,
    })
}

/// Every code byte has exactly one attribution. `map` must be sorted
/// by start, made of non-empty ranges that neither overlap nor leave a gap,
/// start at 0 and end at `code_bytes`; their lengths must add up to
/// `accounted`, the mapped and unmapped bytes Sonatina reports.
fn check_conservation(map: &[PcRange], code_bytes: u32, accounted: u64) -> Result<(), String> {
    let mut cursor = 0u32;
    for range in map {
        if range.start >= range.end {
            return Err(format!(
                "empty or inverted range {}..{}",
                range.start, range.end
            ));
        }
        if range.start < cursor {
            return Err(format!(
                "range {}..{} overlaps the bytes before {cursor}",
                range.start, range.end
            ));
        }
        if range.start > cursor {
            return Err(format!("bytes {cursor}..{} are in no range", range.start));
        }
        cursor = range.end;
    }
    if cursor != code_bytes {
        return Err(format!(
            "ranges end at {cursor}, but the code has {code_bytes} bytes"
        ));
    }
    if u64::from(cursor) != accounted {
        return Err(format!(
            "ranges cover {cursor} bytes, but Sonatina reports {accounted} mapped and unmapped bytes"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn range(start: u32, end: u32) -> PcRange {
        PcRange {
            start,
            end,
            origin: Err("synthetic"),
            debug: PcDebug {
                func: String::new(),
                block: 0,
                unit: None,
                machine_inst: None,
                tag: None,
                is_return: false,
                is_revert: false,
            },
        }
    }

    #[test]
    fn origin_conservation_accepts_an_exact_tiling_and_refuses_everything_else() {
        let tiling = [range(0, 3), range(3, 4), range(4, 9)];
        assert_eq!(check_conservation(&tiling, 9, 9), Ok(()));
        assert_eq!(check_conservation(&[], 0, 0), Ok(()));

        let refused = |map: &[PcRange], code_bytes, accounted, expected: &str| {
            let message = check_conservation(map, code_bytes, accounted).unwrap_err();
            assert!(message.contains(expected), "{message}");
        };
        refused(&[range(0, 3), range(4, 9)], 9, 9, "are in no range");
        refused(&[range(1, 9)], 9, 9, "are in no range");
        refused(&[range(0, 5), range(4, 9)], 9, 9, "overlaps");
        refused(&[range(0, 3), range(3, 3), range(3, 9)], 9, 9, "empty");
        refused(&[range(0, 3), range(3, 8)], 9, 9, "ranges end at 8");
        refused(&[range(0, 3), range(3, 9)], 9, 7, "Sonatina reports 7");
    }

    #[test]
    fn provenance_splits_from_the_right_so_that_the_origin_may_hold_any_character() {
        let origin = "s 3 9 file:///a\nb/m.sol";
        assert_eq!(
            split_provenance(&format!("{origin}\n-\nret")),
            Some((origin, "-", "ret"))
        );
        assert_eq!(split_provenance("\n-\nrev"), Some(("", "-", "rev")));
        assert_eq!(split_provenance("s 3 9 u\n-"), None);
        assert_eq!(split_provenance("s 3 9 u"), None);
    }
}
