//! The storage locations that `--ethdebug` advertises, checked against the
//! storage of the running code.
//!
//! Each case compiles a fixture, deploys one of its contracts in revm and calls
//! it. The call assigns known values to storage fields. The checks:
//!
//! 1. exactly the expected fields have a storage pointer, each at the slot the
//!    case states, and no two pointers name the same slot;
//! 2. the word in the slot that a pointer names is the value the program
//!    assigned to that field, or 0 for a field it never assigned;
//! 3. for a mapping with a pointer template, the word in the slot that the
//!    template computes for a key is the value assigned for that key, and a
//!    mapping that has no template has none in the resources either;
//! 4. fields that have no pointer are not claimed to be anywhere: where a case
//!    states where the program really put one, the word is there, which shows
//!    what the missing pointer would have had to say;
//! 5. a field that no code accesses has the slot that the same field has in a
//!    contract that accesses it.

use std::collections::BTreeSet;

use revm::primitives::{U256, keccak256};
use serde_json::Value;

#[path = "support/ethdebug_output.rs"]
mod ethdebug_output;

use ethdebug_output::{CALLER, call_data, compile, execute, repo_root};

/// A contract of a fixture and what its `main()` does to its storage.
struct Case {
    fixture: &'static str,
    contract: &'static str,
    /// Whether the contract dispatches on a selector (it imports `std.dispatch`).
    dispatches: bool,
    /// The fields that must have a storage pointer, in declaration order, and the
    /// slot of each.
    pointers: &'static [(&'static str, u64)],
    /// A field with a pointer and the word its slot holds after the call.
    held: &'static [(&'static str, Held)],
    /// A mapping field with a template, a key and the word the entry holds.
    entries: &'static [(&'static str, Key, Held)],
    /// Mapping fields that have a template, each with the slot that the
    /// template starts from; every other mapping has none.
    templates: &'static [(&'static str, u64)],
    /// Slots that the program wrote for fields without a pointer, and the words.
    unlocated: &'static [(u128, Held)],
}

#[derive(Clone, Copy)]
enum Key {
    Word(u64),
    Caller,
}

/// A word that a slot holds.
#[derive(Clone, Copy)]
enum Held {
    /// The number.
    Number(u64),
    /// The `n` lowest bits set.
    Ones(usize),
    /// 2^256 minus the number: the word of a negative integer.
    Negative(u64),
}

impl Held {
    fn word(self) -> U256 {
        match self {
            Held::Number(n) => U256::from(n),
            Held::Ones(bits) if bits >= 256 => U256::MAX,
            Held::Ones(bits) => (U256::from(1u8) << bits) - U256::from(1u8),
            Held::Negative(n) => U256::ZERO.wrapping_sub(U256::from(n)),
        }
    }
}

const fn n(value: u64) -> Held {
    Held::Number(value)
}

const CASES: &[Case] = &[
    Case {
        fixture: "storage-slots",
        contract: "Slots",
        dispatches: true,
        pointers: &[
            ("first", 0),
            ("owner", 1),
            ("second", 2),
            ("digest", 3),
            ("last", 7),
        ],
        held: &[
            ("first", n(11)),
            ("owner", n(0x22)),
            ("second", n(33)),
            ("digest", n(44)),
            ("last", n(55)),
        ],
        entries: &[
            ("balances", Key::Word(0x66), n(66)),
            ("marks", Key::Word(7), n(77)),
        ],
        templates: &[("balances", 5), ("marks", 6)],
        unlocated: &[],
    },
    // A bool is one whole slot in std, so the fields after it are in place.
    Case {
        fixture: "storage-slots",
        contract: "AfterBool",
        dispatches: true,
        pointers: &[("head", 0), ("flag", 1), ("tail", 2)],
        held: &[("head", n(1)), ("flag", n(1)), ("tail", n(3))],
        entries: &[("marks", Key::Word(5), n(9))],
        templates: &[("marks", 3)],
        unlocated: &[],
    },
    Case {
        fixture: "storage-fields",
        contract: "StorageFields",
        dispatches: true,
        pointers: &[("count", 0), ("untouched", 1)],
        held: &[("count", n(17)), ("untouched", n(0))],
        entries: &[("balances", Key::Caller, n(17))],
        templates: &[("balances", 3)],
        unlocated: &[],
    },
    // A module that sees no std class: slots follow the declaration order, and
    // a `()` field takes one.
    Case {
        fixture: "no-std",
        contract: "AfterUnit",
        dispatches: false,
        pointers: &[("v", 0), ("w", 2)],
        held: &[("v", n(3)), ("w", n(7))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    Case {
        fixture: "no-std",
        contract: "Tagged",
        dispatches: false,
        pointers: &[("a", 0), ("w", 4)],
        held: &[("a", n(5)), ("w", n(9))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    // Hull assigns no slot to a bool field, so it has none, and the field after
    // it is at its declaration index.
    Case {
        fixture: "no-std",
        contract: "WithBool",
        dispatches: false,
        pointers: &[("a", 0), ("c", 2)],
        held: &[("a", n(1)), ("c", n(9))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    // The size table of std: strings, memory strings and mappings take one slot.
    Case {
        fixture: "types",
        contract: "Early",
        dispatches: true,
        pointers: &[("a", 0), ("c", 2), ("h", 7)],
        held: &[("a", n(1)), ("c", n(3)), ("h", n(8))],
        entries: &[],
        templates: &[("e", 4)],
        unlocated: &[],
    },
    Case {
        fixture: "types",
        contract: "AfterBool",
        dispatches: true,
        pointers: &[("a", 0), ("b", 1), ("c", 2)],
        held: &[("a", n(1)), ("b", n(0)), ("c", n(3))],
        entries: &[],
        templates: &[("d", 3)],
        unlocated: &[],
    },
    // A `()` field is one slot in Hull and none in std: a module that sees std
    // puts the field after it at the next slot.
    Case {
        fixture: "types",
        contract: "AfterUnit",
        dispatches: true,
        pointers: &[("v", 0), ("w", 1)],
        held: &[("v", n(3)), ("w", n(7))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    // Fields of types that std stores as a whole word each, none of them written.
    Case {
        fixture: "types",
        contract: "Types",
        dispatches: true,
        pointers: &[("small", 0), ("flag", 1), ("owner", 2), ("hash", 3)],
        held: &[
            ("small", n(0)),
            ("flag", n(0)),
            ("owner", n(0)),
            ("hash", n(0)),
        ],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    // A bool, narrow unsigned integers and signed integers, with all bits set
    // where the type has bits to set. std stores the whole word of each in a slot
    // of its own, so the pointer is the whole slot.
    Case {
        fixture: "storage-layout",
        contract: "AfterNarrow",
        dispatches: true,
        pointers: &[
            ("head", 0),
            ("flag", 1),
            ("small", 2),
            ("wide", 3),
            ("low", 4),
            ("deep", 5),
            ("tail", 6),
        ],
        held: &[
            ("head", n(2)),
            ("flag", n(1)),
            ("small", Held::Ones(8)),
            ("wide", Held::Ones(128)),
            ("low", Held::Negative(1)),
            ("deep", Held::Negative(256)),
            ("tail", n(77)),
        ],
        entries: &[("marks", Key::Word(5), n(55))],
        templates: &[("marks", 7)],
        unlocated: &[],
    },
    // `()` is no slot in std.
    Case {
        fixture: "storage-layout",
        contract: "AfterUnit",
        dispatches: true,
        pointers: &[("v", 0), ("w", 1)],
        held: &[("v", n(3)), ("w", n(7))],
        entries: &[("m", Key::Word(9), n(99))],
        templates: &[("m", 2)],
        unlocated: &[],
    },
    // A struct and a tuple of two words take two slots each. Neither has a
    // pointer: which slots a user type takes is its own instances' business.
    Case {
        fixture: "storage-layout",
        contract: "AfterCompounds",
        dispatches: true,
        pointers: &[("after_pair", 2), ("after_tuple", 5)],
        held: &[("after_pair", n(20)), ("after_tuple", n(60))],
        entries: &[("m", Key::Word(2), n(22))],
        templates: &[("m", 6)],
        unlocated: &[(0, n(10)), (1, n(11)), (3, n(50)), (4, n(51))],
    },
    // No code accesses the first two fields, and they have their slots anyway.
    Case {
        fixture: "storage-layout",
        contract: "NeverAccessed",
        dispatches: true,
        pointers: &[("unused_word", 2), ("used", 3)],
        held: &[("unused_word", n(0)), ("used", n(42))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    Case {
        fixture: "storage-layout",
        contract: "Accessed",
        dispatches: true,
        pointers: &[("unused_word", 2), ("used", 3)],
        held: &[("unused_word", n(3)), ("used", n(42))],
        entries: &[],
        templates: &[],
        unlocated: &[(0, n(1)), (1, n(2))],
    },
    // The program writes a constant `StorageSize` of 7: `wide` is at slot 1 to
    // 7, and the fields after it follow. `wide` has no pointer.
    Case {
        fixture: "storage-custom",
        contract: "CustomSize",
        dispatches: true,
        pointers: &[("first", 0), ("second", 8)],
        held: &[("first", n(1)), ("second", n(2))],
        entries: &[("marks", Key::Word(3), n(33))],
        templates: &[("marks", 9)],
        unlocated: &[(1, n(31))],
    },
    // The `StorageSize` of `moving` reads storage and is 3 when `tail` is
    // written, so the program puts `tail` at slot 5. No pointer names it, and the
    // mapping after it has no template.
    Case {
        fixture: "storage-custom",
        contract: "NotConstant",
        dispatches: true,
        pointers: &[("count", 0), ("before", 1)],
        held: &[("count", n(2)), ("before", n(11))],
        entries: &[],
        templates: &[],
        unlocated: &[(5, n(77))],
    },
    // A constant `StorageSize` that evaluation does not fold, because it loops:
    // `after` is at slot 4 when the program runs, and no pointer names it.
    Case {
        fixture: "storage-custom",
        contract: "Loops",
        dispatches: true,
        pointers: &[("first", 0)],
        held: &[("first", n(1))],
        entries: &[],
        templates: &[],
        unlocated: &[(4, n(5))],
    },
    // A `StorageSize` of 2^64 puts `after` out of the 64 bits that a pointer has:
    // it is at slot 2^64 + 1 when the program runs.
    Case {
        fixture: "storage-custom",
        contract: "Beyond",
        dispatches: true,
        pointers: &[("first", 0)],
        held: &[("first", n(1))],
        entries: &[],
        templates: &[],
        unlocated: &[((1 << 64) + 1, n(5))],
    },
    // A `StorageSize` that reverts when it runs, and one that recurses deeper
    // than evaluation unfolds. Nothing accesses the fields after them, so the
    // programs run; the fields after them have no slot to name.
    Case {
        fixture: "storage-custom",
        contract: "Reverts",
        dispatches: true,
        pointers: &[("first", 0)],
        held: &[("first", n(1))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
    Case {
        fixture: "storage-custom",
        contract: "Exhausts",
        dispatches: true,
        pointers: &[("first", 0)],
        held: &[("first", n(1))],
        entries: &[],
        templates: &[],
        unlocated: &[],
    },
];

/// The slot a pointer template computes for `key`. A template is a tree of
/// `{"~keccak256": [...]}` and `{"~wordsized": n | "key"}`; the hash is of the
/// concatenated words.
fn evaluate(expression: &Value, key: U256) -> Vec<u8> {
    let object = expression.as_object().expect("an object");
    let (operator, operand) = object.iter().next().expect("one operator");
    assert_eq!(object.len(), 1, "{expression}");
    match operator.as_str() {
        "~wordsized" => {
            let word = match operand {
                Value::String(name) => {
                    assert_eq!(name, "key");
                    key
                }
                Value::Number(number) => U256::from(number.as_u64().unwrap()),
                other => panic!("{other}"),
            };
            word.to_be_bytes::<32>().to_vec()
        }
        "~keccak256" => {
            let parts: Vec<u8> = operand
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|part| evaluate(part, key))
                .collect();
            keccak256(&parts).to_vec()
        }
        other => panic!("unknown operator {other}"),
    }
}

/// The fields of the runtime program of `contract` that have a storage pointer,
/// with the slot of each, in declaration order.
fn pointers_of(fixture: &str, contract: &str) -> Vec<(String, u64)> {
    let dir = repo_root().join("tests/ethdebug").join(fixture);
    let output = compile(&dir, &["--ethdebug"]);
    let [_, (runtime_program, _)] = output.programs(contract);
    runtime_program["context"]["variables"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|variable| {
            let pointer = variable.get("pointer")?;
            Some((
                variable["identifier"].as_str().unwrap().to_owned(),
                pointer["slot"].as_u64().unwrap(),
            ))
        })
        .collect()
}

fn run(case: &Case) {
    let name = format!("{} {}", case.fixture, case.contract);
    let dir = repo_root().join("tests/ethdebug").join(case.fixture);
    let output = compile(&dir, &["--ethdebug"]);
    let [_, (runtime_program, runtime)] = output.programs(case.contract);
    let creation = output.bytes(&format!("{}.bin", case.contract));
    let resources = output.resources();

    // The fields of the program-level context, in declaration order.
    let fields = runtime_program["context"]["variables"].as_array().unwrap();
    let slot_of = |field: &str| -> Option<U256> {
        let variable = fields
            .iter()
            .find(|variable| variable["identifier"] == field)
            .unwrap_or_else(|| panic!("{name}: no field `{field}`"));
        let pointer = variable.get("pointer")?;
        assert_eq!(pointer["location"], "storage", "{name}: {variable}");
        assert_eq!(pointer["name"], field, "{name}: {variable}");
        // A pointer names a whole slot.
        assert!(
            pointer.get("offset").is_none() && pointer.get("length").is_none(),
            "{name}: {variable}"
        );
        Some(U256::from(pointer["slot"].as_u64().unwrap()))
    };

    // 1. Which fields have a pointer, and where it points.
    let with_pointer: Vec<(&str, u64)> = fields
        .iter()
        .filter(|variable| variable.get("pointer").is_some())
        .map(|variable| {
            (
                variable["identifier"].as_str().unwrap(),
                variable["pointer"]["slot"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        with_pointer, case.pointers,
        "{name}: fields with a pointer, and their slots"
    );
    // The slots of pointers, as the compiler wrote them, and of the starts of
    // mapping templates (which step 3 checks against the compiler's output), are
    // all different: std shares no slot between fields.
    let mut taken: Vec<u64> = with_pointer.iter().map(|(_, slot)| *slot).collect();
    taken.extend(case.templates.iter().map(|(_, slot)| *slot));
    let distinct: BTreeSet<u64> = taken.iter().copied().collect();
    assert_eq!(distinct.len(), taken.len(), "{name}: overlapping slots");

    // Run `main()` once.
    let data = if case.dispatches {
        call_data("main()", &[])
    } else {
        Vec::new()
    };
    let execution = execute(&creation, &runtime, &[data]);
    let stored = |slot: U256| execution.storage.get(&slot).copied().unwrap_or_default();

    // 2. What the advertised slots hold.
    for (field, value) in case.held {
        let slot = slot_of(field).unwrap_or_else(|| panic!("{name}: `{field}` has no pointer"));
        assert_eq!(
            stored(slot),
            value.word(),
            "{name}: the slot {slot} that `{field}` advertises"
        );
    }
    // 3. The entries of mappings.
    let templates = resources["pointers"].as_object().unwrap();
    let prefix = format!("solcore${}$", case.contract);
    let found: BTreeSet<&str> = templates
        .keys()
        .filter_map(|key| key.strip_prefix(&prefix)?.strip_suffix("$entry"))
        .collect();
    assert_eq!(
        found,
        case.templates.iter().map(|(field, _)| *field).collect(),
        "{name}: mappings with a template"
    );
    for (field, slot) in case.templates {
        let template = &templates[&format!("{prefix}{field}$entry")];
        // The slot of the mapping is the base of the hash of an entry.
        assert_eq!(
            template["for"]["slot"]["~keccak256"][0],
            serde_json::json!({"~wordsized": slot}),
            "{name}: the slot that the template of `{field}` starts from"
        );
    }
    for (field, key, value) in case.entries {
        let template = &templates[&format!("{prefix}{field}$entry")];
        assert_eq!(template["expect"], serde_json::json!(["key"]));
        assert_eq!(template["for"]["location"], "storage");
        let key = match key {
            Key::Word(word) => U256::from(*word),
            Key::Caller => U256::from_be_slice(CALLER.as_slice()),
        };
        let slot = U256::from_be_slice(&evaluate(&template["for"]["slot"], key));
        assert_eq!(
            stored(slot),
            value.word(),
            "{name}: the entry of `{field}` that its template locates"
        );
    }
    // 4. Fields without a pointer.
    for (slot, value) in case.unlocated {
        assert_eq!(
            stored(U256::from(*slot)),
            value.word(),
            "{name}: slot {slot}"
        );
    }
    println!(
        "{name}: {} pointers and {} entries checked against {} stored words",
        case.held.len(),
        case.entries.len(),
        execution.storage.len()
    );
}

#[test]
fn storage_pointers_name_the_slots_the_running_code_uses() {
    for case in CASES {
        run(case);
    }
}

/// A field that no code reads or writes has the slot that the field has when
/// code does. `NeverAccessed` and `Accessed` declare the same fields.
#[test]
fn a_field_that_no_code_accesses_has_the_slot_it_would_have_if_it_were_accessed() {
    let never = pointers_of("storage-layout", "NeverAccessed");
    let accessed = pointers_of("storage-layout", "Accessed");
    assert_eq!(never, accessed);
    assert_eq!(
        never,
        [("unused_word".to_owned(), 2), ("used".to_owned(), 3)]
    );
}
