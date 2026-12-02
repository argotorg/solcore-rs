//! Contract storage fields as the variables of a runtime program.
//!
//! A field is listed with its type whenever the type has a description. Where
//! it is stored is not worked out here: the specializer folds the `StorageSize`
//! of the fields declared before it (std's product instance sums them) and
//! records the slot it gets, and for a contract that sees none of std's
//! field-access classes Hull records the slot it assigns, the declaration index.
//! A field has a slot in `FieldFacts` when that number is a constant of the
//! compiler, and none after a field whose size it cannot fold.
//!
//! A field with a slot gets a pointer when std stores its type as one `rep` word
//! in a slot of its own, with nothing packed beside it: `word`, `bool` (`0` or
//! `1`), `uint8` to `uint256`, `int8` to `int256`, `bytes32` and `address`
//! (`StorageType` and `CanStore` in `std/std.sol`, `std/unsigned.sol` and
//! `std/signed.sol` store the `rep` word with `sstore`). The type description of
//! a number, a `bool` or an `address` has no width: the draft takes it from the
//! length of the location. The pointer therefore names the bytes that hold the
//! value, right-aligned in the slot: `offset` counts from the most significant
//! byte of the 32-byte word, so a value `n` bytes wide is at `offset` `32 - n`
//! with `length` `n` (see `stored_width`). A type of 32 bytes names the whole
//! slot. A mapping from one-word keys to one-word values has no bytes of its own,
//! and its entries are reached through a pointer template that starts at the slot;
//! the region of an entry names the bytes of its slot that a field of the value
//! type would, so the entry of a `mapping(k => address)` is 20 bytes.
//!
//! The pointer of a field is a template of the resources document (`slot-<n>`
//! for a whole word, or `slot-<n>-<offset>-<length>` for a narrow value), which
//! states the slot once so that the listing of a field at each instruction does
//! not repeat it.
//!
//! Limitation: a user data type, a `string`, a `bytes` or an array has a type, and
//! a slot when its place is known, and no pointer. A tuple has a slot when its
//! place is known and neither a type description nor a pointer. Which slots a user
//! data type takes, and how it fills them, is decided by its `StorageSize` and
//! `CanStore` instances, which the compiler may derive or the program may write.
//! A tuple's layout is fixed by std, but the writer is given the slot where it
//! starts and not the slots of its members, and a pointer is one range of one
//! slot.
//!
//! A user data type of two or more constructors is a `variant` with one case for
//! each constructor, and has no pointer even where it has a slot and fills one
//! word. Std stores such a value as nested tags, a word of 0 or 1 at the slot and
//! the tag of the next level, or the payload, from the following slot on (the
//! `sum` instances of `std/StorageGeneric.sol`), so a type of `n` constructors
//! takes at least `n - 1` slots with no payload. The first word is 0 for the first
//! constructor and 1 for every other one: it is the declaration index only for two
//! constructors. A pointer to the first word, or to the whole slot, would be
//! read by the draft's standard interpretation of a `variant` as the
//! discriminant, and would name the wrong case. The writer states no location
//! for such a value, and the description of the type does not depend on one.
//!
//! The debug writer does not guess a size anywhere: a slot is a fact it is given.
//! The specializer gives one only for a contract whose sizes it has seen add up
//! as the slot assumes (the size of `()` is 0 and the instance for a product
//! adds), and drops the slots of a contract that the code of an access disagrees
//! with.

use ethdebug::{ByteRange, Pointer, Template, Variable, is_pointer_identifier};
use hir_ty::{BuiltinTyCtor, Ty, TyCtor, TyKind, UserTyCtorKind, is_canonical_std_def_named};
use hull::FieldFacts;

use super::{
    Resources,
    types::{Env, locate, stored_width},
};

/// The bytes of a storage slot.
const WORD_BYTES: u8 = 32;

/// What the variables of contract `contract` are: the list for every
/// instruction, which leaves out each declaration to keep the file small, and the
/// list of the program-level context, which has them.
pub(super) struct Fields {
    pub(super) per_instruction: Vec<Variable>,
    pub(super) program: Vec<Variable>,
}

pub(super) fn fields<'db>(
    env: &Env<'_, 'db>,
    resources: &mut Resources<'db>,
    contract: &str,
    facts: &[FieldFacts<'db>],
) -> Fields {
    let mut out = Fields {
        per_instruction: Vec::new(),
        program: Vec::new(),
    };
    for field in facts {
        let ty = field.ty;
        if let (Some(slot), Some((key, value))) = (field.slot, mapping_parts(env, ty))
            && one_word(env, key)
            && one_word(env, value)
        {
            // The key is the word that std's `Typedef.rep` gives; it is the
            // value itself for the one-word types above, and not for others.
            let name = format!("solcore${contract}${}$entry", field.name);
            if is_pointer_identifier(&name) {
                let bytes = stored_width(env, value).and_then(byte_range);
                resources.add_template(name, Template::MappingEntry { slot, bytes });
            }
        }
        let pointer = field.slot.zip(stored_width(env, ty)).map(|(slot, width)| {
            let bytes = byte_range(width);
            let name = slot_template_name(slot, bytes);
            resources.add_template(name.clone(), Template::StorageSlot { slot, bytes });
            Pointer::Template(name)
        });
        let variable = Variable {
            identifier: field.name.clone(),
            declaration: None,
            ty: resources.types.describe(env, ty),
            pointer,
        };
        out.program.push(Variable {
            declaration: locate(env, field.declaration),
            ..variable.clone()
        });
        out.per_instruction.push(variable);
    }
    out
}

/// The bytes of the slot that a value `width` bytes wide holds, at the low end: none
/// for a whole slot.
fn byte_range(width: u8) -> Option<ByteRange> {
    (width < WORD_BYTES).then_some(ByteRange {
        offset: WORD_BYTES - width,
        length: width,
    })
}

/// The pointer template name for a constant storage slot, or a byte slice of it.
fn slot_template_name(slot: u64, bytes: Option<ByteRange>) -> String {
    match bytes {
        None => format!("slot-{slot}"),
        Some(ByteRange { offset, length }) => format!("slot-{slot}-{offset}-{length}"),
    }
}

fn is_std<'db>(env: &Env<'_, 'db>, ty: Ty<'db>, name: &str, arity: usize) -> bool {
    match ty.kind(env.db) {
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } => {
            user.kind == UserTyCtorKind::Adt
                && args.len() == arity
                && is_canonical_std_def_named(env.db, user.def, name)
        }
        _ => false,
    }
}

/// `word`, `uint256`, `bytes32` and `address`, whose load and store move the
/// whole word of the slot unchanged.
fn one_word<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> bool {
    matches!(
        ty.kind(env.db),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Word),
            args,
        } if args.is_empty()
    ) || ["uint256", "bytes32", "address"]
        .iter()
        .any(|name| is_std(env, ty, name, 0))
}

fn mapping_parts<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<(Ty<'db>, Ty<'db>)> {
    if !is_std(env, ty, "mapping", 2) {
        return None;
    }
    match ty.kind(env.db) {
        TyKind::Named { args, .. } => Some((args[0], args[1])),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use hull::origin::SourceTable;
    use solcore_test_utils::run_in_large_stack;

    use super::{super::test_support::lower_case, *};

    /// The fields of `contract` in the fixture `types`: each one's identifier
    /// and pointer slot, with the resources they filled.
    fn listed(contract: &str) -> (Vec<(String, Option<u64>)>, Resources<'static>, Fields) {
        listed_in("types", contract)
    }

    /// The same for the contract of the fixture directory `case`.
    fn listed_in(
        case: &str,
        contract: &str,
    ) -> (Vec<(String, Option<u64>)>, Resources<'static>, Fields) {
        let (db, _, program) = lower_case(case);
        let sources = SourceTable::from_program(db, &program);
        let env = Env {
            db,
            sources: &sources,
        };
        let mut resources = Resources::new();
        let facts = &program.debug.contracts[contract];
        let fields = fields(&env, &mut resources, contract, facts);
        let slots = fields
            .per_instruction
            .iter()
            .map(|field| {
                let slot = field.pointer.as_ref().map(|pointer| {
                    let Pointer::Template(name) = pointer else {
                        unreachable!("a field's pointer is a template: {pointer:?}")
                    };
                    resources
                        .templates()
                        .into_iter()
                        .find_map(|(found, template)| match template {
                            Template::StorageSlot { slot, .. } if found == *name => Some(slot),
                            _ => None,
                        })
                        .unwrap_or_else(|| panic!("no slot template `{name}`"))
                });
                (field.identifier.clone(), slot)
            })
            .collect();
        (slots, resources, fields)
    }

    fn named(slots: &[(&str, Option<u64>)]) -> Vec<(String, Option<u64>)> {
        slots
            .iter()
            .map(|(name, slot)| ((*name).to_owned(), *slot))
            .collect()
    }

    #[test]
    fn a_field_has_a_pointer_when_it_is_a_whole_word_at_a_known_slot() {
        run_in_large_stack(|| {
            let (slots, resources, fields) = listed("Early");
            // `b` and `d` are one slot each in std, but are no whole word of
            // their own; `e` to `g` are mappings, and `h` follows them.
            assert_eq!(
                slots,
                named(&[
                    ("a", Some(0)),
                    ("b", None),
                    ("c", Some(2)),
                    ("d", None),
                    ("e", None),
                    ("f", None),
                    ("g", None),
                    ("h", Some(7)),
                ])
            );
            // Every field has a type, and only the program-level list has
            // declarations.
            assert!(
                fields
                    .per_instruction
                    .iter()
                    .all(|field| field.ty.is_some())
            );
            assert!(
                fields
                    .per_instruction
                    .iter()
                    .all(|f| f.declaration.is_none())
            );
            assert!(
                fields
                    .program
                    .iter()
                    .all(|field| field.declaration.is_some())
            );
            assert_eq!(fields.program.len(), fields.per_instruction.len());
            // Only a mapping from one-word keys to one-word values has an entry
            // template, named for the contract and the field, at the field's own
            // slot. `e` maps to `address`, so its entry is the 20 bytes of an
            // address. Each constant storage field slot has a template of its own.
            assert_eq!(
                resources.templates(),
                [
                    (
                        "slot-0".to_owned(),
                        Template::StorageSlot {
                            slot: 0,
                            bytes: None
                        }
                    ),
                    (
                        "slot-2".to_owned(),
                        Template::StorageSlot {
                            slot: 2,
                            bytes: None
                        }
                    ),
                    (
                        "slot-7-12-20".to_owned(),
                        Template::StorageSlot {
                            slot: 7,
                            bytes: Some(ByteRange {
                                offset: 12,
                                length: 20
                            })
                        }
                    ),
                    (
                        "solcore$Early$e$entry".to_owned(),
                        Template::MappingEntry {
                            slot: 4,
                            bytes: Some(ByteRange {
                                offset: 12,
                                length: 20
                            })
                        }
                    )
                ]
            );
        });
    }

    #[test]
    fn a_field_after_a_bool_or_a_narrow_integer_has_a_pointer() {
        run_in_large_stack(|| {
            // A `bool` and the integer types of std each take one whole slot, so
            // the fields around them are in place. `b` and `c` are described as a
            // number and a bool, and their pointers name the bytes that hold them.
            let (slots, resources, _) = listed("AfterBool");
            assert_eq!(
                slots,
                named(&[("a", Some(0)), ("b", Some(1)), ("c", Some(2)), ("d", None)])
            );
            // `d` is a mapping of one-word keys and values, and has a template
            // that starts at its slot; `a`, `b`, and `c` each have slot templates.
            assert_eq!(
                resources.templates(),
                [
                    (
                        "slot-0".to_owned(),
                        Template::StorageSlot {
                            slot: 0,
                            bytes: None
                        }
                    ),
                    (
                        "slot-1-31-1".to_owned(),
                        Template::StorageSlot {
                            slot: 1,
                            bytes: Some(ByteRange {
                                offset: 31,
                                length: 1
                            })
                        }
                    ),
                    (
                        "slot-2".to_owned(),
                        Template::StorageSlot {
                            slot: 2,
                            bytes: None
                        }
                    ),
                    (
                        "solcore$AfterBool$d$entry".to_owned(),
                        Template::MappingEntry {
                            slot: 3,
                            bytes: None
                        }
                    )
                ]
            );
            // `Types` begins with a `uint8`, a `bool`, an `address` and a
            // `bytes32`, which have a pointer each; `text` is a reference to a
            // string, `nested` a mapping of mappings and `words` an array.
            let (slots, resources, fields) = listed("Types");
            assert_eq!(
                slots,
                named(&[
                    ("small", Some(0)),
                    ("flag", Some(1)),
                    ("owner", Some(2)),
                    ("hash", Some(3)),
                    ("text", None),
                    ("nested", None),
                    ("words", None),
                ])
            );
            assert_eq!(
                resources.templates(),
                [
                    (
                        "slot-0-31-1".to_owned(),
                        Template::StorageSlot {
                            slot: 0,
                            bytes: Some(ByteRange {
                                offset: 31,
                                length: 1
                            })
                        }
                    ),
                    (
                        "slot-1-31-1".to_owned(),
                        Template::StorageSlot {
                            slot: 1,
                            bytes: Some(ByteRange {
                                offset: 31,
                                length: 1
                            })
                        }
                    ),
                    (
                        "slot-2-12-20".to_owned(),
                        Template::StorageSlot {
                            slot: 2,
                            bytes: Some(ByteRange {
                                offset: 12,
                                length: 20
                            })
                        }
                    ),
                    (
                        "slot-3".to_owned(),
                        Template::StorageSlot {
                            slot: 3,
                            bytes: None
                        }
                    ),
                ]
            );
            assert_eq!(fields.per_instruction.len(), 7);
        });
    }

    #[test]
    fn a_field_after_a_unit_field_has_the_slot_of_the_module_that_places_it() {
        run_in_large_stack(|| {
            // A module that sees std sizes `()` as 0, so `w` is at slot 1. Hull
            // numbers the fields by declaration index and does not lower a `()`
            // field, so `w` is at slot 2 where Hull lowers the access. The unit
            // field has no pointer in either module.
            for (case, w) in [("no-std", 2), ("types", 1)] {
                let (slots, _, fields) = listed_in(case, "AfterUnit");
                assert_eq!(
                    slots,
                    named(&[("v", Some(0)), ("u", None), ("w", Some(w))]),
                    "{case}"
                );
                assert!(fields.per_instruction[2].ty.is_some(), "{case}");
            }
        });
    }

    #[test]
    fn a_field_of_a_type_with_three_constructors_has_a_type_and_no_pointer() {
        run_in_large_stack(|| {
            let (slots, _, fields) = listed_in("no-std", "Tagged");
            // `Shape` (three constructors), `Holder` (a struct that holds it) and
            // `Flip` (two constructors) all have a type, and none has a pointer.
            // The fields around them have the pointers of the slots Hull gave them.
            assert_eq!(
                slots,
                named(&[
                    ("a", Some(0)),
                    ("s", None),
                    ("h", None),
                    ("f", None),
                    ("w", Some(4))
                ])
            );
            assert!(
                fields
                    .per_instruction
                    .iter()
                    .all(|field| field.ty.is_some())
            );
        });
    }

    /// The slots that the specializer recorded for the fields of `Wide`, whose
    /// types hold a data type of three or more constructors, and the pointers
    /// they have. The sizes follow `std/StorageGeneric.sol`: a sum takes one slot
    /// for its tag and the larger of its sides, so `Dir` (`North | East | South`)
    /// takes 2, `Day` (five constructors) 4, `Quad` 10, a struct or a tuple the
    /// sum of its fields, and a mapping 1.
    #[test]
    fn fields_that_hold_a_type_of_several_constructors_have_slots_and_no_pointer() {
        run_in_large_stack(|| {
            let (slots, resources, fields) = listed("Wide");
            assert_eq!(
                recorded("types", "Wide"),
                named(&[
                    ("dir", Some(0)),
                    ("day", Some(2)),
                    ("quad", Some(6)),
                    ("holder", Some(16)),
                    ("pair", Some(19)),
                    ("table", Some(22)),
                ])
            );
            // No field has a pointer. Every field has a type but `pair`: a tuple
            // field has no description, whatever it holds (the tuple field `t` of
            // `storage-layout` has none either). A tuple that holds such a type is
            // described as a type in the tests of the type table.
            assert!(slots.iter().all(|(_, slot)| slot.is_none()), "{slots:?}");
            let untyped: Vec<&str> = fields
                .per_instruction
                .iter()
                .filter(|field| field.ty.is_none())
                .map(|field| field.identifier.as_str())
                .collect();
            assert_eq!(untyped, ["pair"]);
            assert!(
                fields
                    .per_instruction
                    .iter()
                    .all(|field| field.pointer.is_none())
            );
            // The mapping has a value that is no word, so it has no template.
            assert!(resources.templates().is_empty());
        });
    }

    #[test]
    fn a_pointer_names_the_bytes_at_the_low_end_of_the_slot_that_hold_the_value() {
        run_in_large_stack(|| {
            let (_, resources, fields) = listed_in("storage-layout", "Narrow");
            let templates = resources.templates();
            // Offsets count from the most significant byte of the 32-byte word.
            let ranges: Vec<_> = fields
                .per_instruction
                .iter()
                .map(|field| match &field.pointer {
                    Some(Pointer::Template(name)) => {
                        let (slot, bytes) = templates
                            .iter()
                            .find_map(|(found, template)| match template {
                                Template::StorageSlot { slot, bytes } if found == name => {
                                    Some((*slot, *bytes))
                                }
                                _ => None,
                            })
                            .unwrap_or_else(|| panic!("no slot template `{name}`"));
                        (
                            field.identifier.as_str(),
                            slot,
                            bytes.map(|bytes| (bytes.offset, bytes.length)),
                        )
                    }
                    other => panic!("{}: {other:?}", field.identifier),
                })
                .collect();
            assert_eq!(
                ranges,
                [
                    ("u8", 0, Some((31, 1))),
                    ("u16", 1, Some((30, 2))),
                    ("u32", 2, Some((28, 4))),
                    ("u64", 3, Some((24, 8))),
                    ("u128", 4, Some((16, 16))),
                    ("u256", 5, None),
                    ("flag", 6, Some((31, 1))),
                    ("owner", 7, Some((12, 20))),
                    ("hash", 8, None),
                    ("i8", 9, Some((31, 1))),
                    ("i16", 10, Some((30, 2))),
                    ("i32", 11, Some((28, 4))),
                    ("i64", 12, Some((24, 8))),
                    ("i128", 13, Some((16, 16))),
                    ("i256", 14, None),
                ]
            );
            // A signed integer is a signed number, and not a struct of a word.
            let described = |name: &str| {
                let ty = fields
                    .per_instruction
                    .iter()
                    .find(|field| field.identifier == name)
                    .and_then(|field| field.ty.as_ref())?;
                match ty {
                    ethdebug::TypeRef::Id(id) => Some(resources.types()[*id as usize].to_json()),
                    ethdebug::TypeRef::Inline(desc) => Some(desc.to_json()),
                }
            };
            assert_eq!(
                described("i8"),
                Some(serde_json::json!({"kind": "number", "label": "int8", "signed": true}))
            );
            assert_eq!(
                described("i256"),
                Some(serde_json::json!({"kind": "number", "label": "int256", "signed": true}))
            );
            assert_eq!(
                described("u8"),
                Some(serde_json::json!({"kind": "number", "label": "uint8"}))
            );
        });
    }

    /// The slot that Hull has for each field of `contract` in the fixture `case`,
    /// by field name.
    fn recorded(case: &str, contract: &str) -> Vec<(String, Option<u64>)> {
        let (_, _, program) = lower_case(case);
        program.debug.contracts[contract]
            .iter()
            .map(|field| (field.name.clone(), field.slot))
            .collect()
    }

    #[test]
    fn the_slot_of_a_field_is_recorded_whether_or_not_it_has_a_pointer() {
        run_in_large_stack(|| {
            // A struct and a tuple take two slots each, and are not whole words,
            // so they have a slot and no pointer.
            assert_eq!(
                recorded("storage-layout", "AfterCompounds"),
                named(&[
                    ("p", Some(0)),
                    ("after_pair", Some(2)),
                    ("t", Some(3)),
                    ("after_tuple", Some(5)),
                    ("m", Some(6)),
                ])
            );
            // No code accesses `unused_pair` or `unused_word`.
            assert_eq!(
                recorded("storage-layout", "NeverAccessed"),
                named(&[
                    ("unused_pair", Some(0)),
                    ("unused_word", Some(2)),
                    ("used", Some(3)),
                ])
            );
            // A constant `StorageSize` of 7 that the program wrote.
            assert_eq!(
                recorded("storage-custom", "CustomSize"),
                named(&[
                    ("first", Some(0)),
                    ("wide", Some(1)),
                    ("second", Some(8)),
                    ("marks", Some(9)),
                ])
            );
            // A `StorageSize` that reads storage: the field before it is placed,
            // it is placed, and nothing after it.
            assert_eq!(
                recorded("storage-custom", "NotConstant"),
                named(&[
                    ("count", Some(0)),
                    ("before", Some(1)),
                    ("moving", Some(2)),
                    ("tail", None),
                    ("marks", None),
                ])
            );
            // A loop is not folded, and a size of 2^64 does not fit.
            assert_eq!(
                recorded("storage-custom", "Loops"),
                named(&[("first", Some(0)), ("looped", Some(1)), ("after", None)])
            );
            assert_eq!(
                recorded("storage-custom", "Beyond"),
                named(&[("first", Some(0)), ("huge", Some(1)), ("after", None)])
            );
            // A size that reverts, and a recursion that evaluation cannot finish.
            for (contract, field) in [("Reverts", "reverting"), ("Exhausts", "deep")] {
                assert_eq!(
                    recorded("storage-custom", contract),
                    named(&[("first", Some(0)), (field, Some(1)), ("after", None)]),
                    "{contract}"
                );
            }
            // Hull places the fields of a module that sees no std by index, and
            // has no slot for a field it does not lower, such as a bool.
            assert_eq!(
                recorded("no-std", "WithBool"),
                named(&[("a", Some(0)), ("b", None), ("c", Some(2))])
            );
        });
    }

    /// What the fields of the contracts of `programs` come to: contracts, declared
    /// fields, fields with a recorded slot and fields with a pointer.
    #[derive(Default, Debug, PartialEq)]
    struct Counts {
        programs: usize,
        contracts: usize,
        fields: usize,
        slots: usize,
        pointers: usize,
    }

    fn count_fields(dir: &std::path::Path) -> Option<Counts> {
        super::super::test_support::with_lowered(dir, |db, program| {
            let sources = SourceTable::from_program(db, program);
            let env = Env {
                db,
                sources: &sources,
            };
            let mut counts = Counts {
                programs: 1,
                ..Counts::default()
            };
            for (contract, facts) in &program.debug.contracts {
                let mut resources = Resources::new();
                let listed = fields(&env, &mut resources, contract, facts);
                counts.contracts += 1;
                counts.fields += facts.len();
                counts.slots += facts.iter().filter(|field| field.slot.is_some()).count();
                counts.pointers += listed
                    .per_instruction
                    .iter()
                    .filter(|field| field.pointer.is_some())
                    .count();
            }
            counts
        })
    }

    /// Prints how many fields of the contracts of `tests/ethdebug` and
    /// `tests/e2e` have a recorded slot and a pointer. It lowers about two hundred
    /// programs, so it runs on request:
    /// `cargo test -p solcore-sonatina --lib debug::storage::tests::measure -- --ignored --nocapture`.
    #[test]
    #[ignore = "lowers every program of tests/ethdebug and tests/e2e"]
    fn measure_the_fields_of_the_test_corpus() {
        use std::sync::{Arc, Mutex};

        let repo = solcore_test_utils::repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
        let mut dirs: Vec<std::path::PathBuf> = Vec::new();
        for corpus in ["tests/ethdebug", "tests/e2e"] {
            let Ok(entries) = std::fs::read_dir(repo.join(corpus)) else {
                continue;
            };
            dirs.extend(
                entries
                    .map(|entry| entry.unwrap().path())
                    .filter(|path| path.join("main.sol").is_file()),
            );
        }
        dirs.sort();
        let queue = Arc::new(Mutex::new(dirs.clone()));
        type Measured = Vec<(std::path::PathBuf, Option<Counts>)>;
        let results: Arc<Mutex<Measured>> = Arc::default();
        let workers: Vec<_> = (0..6)
            .map(|_| {
                let (queue, results) = (queue.clone(), results.clone());
                std::thread::Builder::new()
                    .stack_size(256 * 1024 * 1024)
                    .spawn(move || {
                        loop {
                            let next = queue.lock().unwrap().pop();
                            let Some(dir) = next else { break };
                            let counts = count_fields(&dir);
                            results.lock().unwrap().push((dir, counts));
                        }
                    })
                    .unwrap()
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        let mut results = results.lock().unwrap();
        results.sort_by(|a, b| a.0.cmp(&b.0));
        let mut total = Counts::default();
        let mut skipped = Vec::new();
        for (dir, counts) in results.iter() {
            let Some(counts) = counts else {
                skipped.push(dir.file_name().unwrap().to_string_lossy().into_owned());
                continue;
            };
            if counts.fields > 0 {
                println!(
                    "{}: {} fields, {} with a slot, {} with a pointer",
                    dir.strip_prefix(&repo).unwrap().display(),
                    counts.fields,
                    counts.slots,
                    counts.pointers
                );
            }
            total.programs += counts.programs;
            total.contracts += counts.contracts;
            total.fields += counts.fields;
            total.slots += counts.slots;
            total.pointers += counts.pointers;
        }
        println!(
            "{} programs lowered ({} skipped: {}); {} contracts, {} declared fields, {} with a recorded slot, {} with a pointer",
            total.programs,
            skipped.len(),
            skipped.join(" "),
            total.contracts,
            total.fields,
            total.slots,
            total.pointers
        );
        assert!(total.pointers <= total.slots && total.slots <= total.fields);
    }
}
