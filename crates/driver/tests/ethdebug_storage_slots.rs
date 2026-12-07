//! The storage locations that `--ethdebug` advertises, checked against the
//! storage of the running code.
//!
//! Each case compiles a fixture, deploys one of its contracts in revm and calls
//! it. The call assigns known values to storage fields. The checks:
//!
//! 1. exactly the expected fields have a storage pointer, each at the slot the
//!    case states, naming the bytes that the width of its type calls for, and no
//!    two pointers name the same slot;
//! 2. the bytes that a pointer names, read as the description of the field's type
//!    says (a big-endian number, in two's complement when it is signed), are the
//!    value the program assigned to that field, or 0 for a field it never
//!    assigned;
//! 3. for a mapping with a pointer template, the word in the slot that the
//!    template computes for a key is the value assigned for that key, and a
//!    mapping that has no template has none in the resources either;
//! 4. fields that have no pointer are not claimed to be anywhere: where a case
//!    states where the program really put one, the word is there, which shows
//!    what the missing pointer would have had to say;
//! 5. a field that no code accesses has the slot that the same field has in a
//!    contract that accesses it;
//! 6. boundary values of every integer width, a `bool`, an `address` and a
//!    `bytes32`, stored through the functions of one contract, are found again in
//!    exactly the bytes that the pointer of the field names, and in no other
//!    slot.

use std::collections::BTreeSet;

use revm::primitives::{U256, keccak256};
use serde_json::Value;

#[path = "support/ethdebug_output.rs"]
mod ethdebug_output;

use ethdebug_output::{CALLER, call_data, compile, execute, for_each_in_parallel, repo_root};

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
    // of its own, and the pointer names the bytes at the low end that hold it.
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
    // Sizes add modulo 2^256: `wrapped` is at slot 0 after 2^64 and 2^256 - 2^64
    // slots, which fits a pointer. The fields before it have none.
    Case {
        fixture: "storage-custom",
        contract: "Wraps",
        dispatches: true,
        pointers: &[("wrapped", 0)],
        held: &[("wrapped", n(5))],
        entries: &[],
        templates: &[],
        unlocated: &[],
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

/// Resolves a pointer template reference to its `for` region, or returns an
/// inline pointer as-is.
fn resolve_pointer<'a>(resources: &'a Value, pointer: &'a Value) -> &'a Value {
    match pointer.get("template").and_then(|name| name.as_str()) {
        Some(name) => {
            let template = &resources["pointers"][name];
            assert_eq!(
                template["expect"],
                serde_json::json!([]),
                "slot template `{name}` takes arguments: {template}"
            );
            &template["for"]
        }
        None => pointer,
    }
}

/// Resolves a `{"id": ...}` type reference in `resources["types"]`.
fn resolve_type<'a>(resources: &'a Value, ty: &'a Value) -> &'a Value {
    match ty.get("id").and_then(|id| id.as_str()) {
        Some(id) => &resources["types"][id],
        None => ty,
    }
}

/// The fields of the runtime program of `contract` that have a storage pointer,
/// with the slot of each, in declaration order.
fn pointers_of(fixture: &str, contract: &str) -> Vec<(String, u64)> {
    let dir = repo_root().join("tests/ethdebug").join(fixture);
    let output = compile(&dir, &["--ethdebug"]);
    let resources = output.resources();
    let [_, (runtime_program, _)] = output.programs(contract);
    runtime_program["context"]["variables"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|variable| {
            let pointer = resolve_pointer(&resources, variable.get("pointer")?);
            Some((
                variable["identifier"].as_str().unwrap().to_owned(),
                pointer["slot"].as_u64().unwrap(),
            ))
        })
        .collect()
}

/// The width in bytes that the label of a type says it has: `uint8` is 1 byte and
/// `int128` 16, an `address` 20, a `bool` 1, and the word types 32. The labels
/// are the source language's names of the types.
fn width_of(label: &str) -> usize {
    match label {
        "bool" => 1,
        "address" => 20,
        "word" | "bytes32" => 32,
        other => {
            let bits = other
                .strip_prefix("uint")
                .or_else(|| other.strip_prefix("int"))
                .and_then(|bits| bits.parse::<usize>().ok())
                .unwrap_or_else(|| panic!("no width for the type `{other}`"));
            bits / 8
        }
    }
}

/// The kind that the description of a type with this label has: a number for
/// the integer types, and the kind that has the type's name for the others
/// (`word` and `bytes32` are 32 bytes).
fn kind_of(label: &str) -> &'static str {
    match label {
        "bool" => "bool",
        "address" => "address",
        "word" | "bytes32" => "bytes",
        _ => "number",
    }
}

/// The bytes of a storage slot that a pointer names.
struct Named {
    slot: U256,
    offset: usize,
    length: usize,
}

/// What the pointer of `variable` names, after checking that it is a pointer
/// template to storage and that the bytes it names are those at the low end of
/// the slot that the width of the type calls for. The offset counts from the
/// most significant byte of the slot's 32-byte word. A type of 32 bytes has
/// neither `offset` nor `length`: it is the whole slot.
fn named(name: &str, resources: &Value, variable: &Value) -> Option<Named> {
    let raw_pointer = variable.get("pointer")?;
    assert!(
        raw_pointer.get("template").is_some(),
        "{name}: expected template pointer in {variable}"
    );
    let pointer = resolve_pointer(resources, raw_pointer);
    assert_eq!(pointer["location"], "storage", "{name}: {variable}");
    assert!(
        pointer.get("name").is_none(),
        "{name}: unexpected pointer name in {pointer}"
    );
    let ty = resolve_type(resources, &variable["type"]);
    let label = ty["label"]
        .as_str()
        .unwrap_or_else(|| panic!("{name}: no type label in {variable}"));
    let width = width_of(label);
    let (offset, length) = if width == 32 {
        assert!(
            pointer.get("offset").is_none() && pointer.get("length").is_none(),
            "{name}: {variable}"
        );
        (0, 32)
    } else {
        (
            pointer["offset"].as_u64().expect("an offset") as usize,
            pointer["length"].as_u64().expect("a length") as usize,
        )
    };
    assert_eq!((offset, length), (32 - width, width), "{name}: {variable}");
    Some(Named {
        slot: U256::from(pointer["slot"].as_u64().unwrap()),
        offset,
        length,
    })
}

/// The value of the bytes that `named` names in `word`, as the description of
/// the type says to read them: a big-endian integer, in two's complement when the
/// description says the number is signed. The result says whether the value is
/// negative and gives its magnitude.
fn read(named: &Named, word: U256, ty: &Value) -> (bool, U256) {
    let label = ty["label"].as_str().expect("a label");
    assert_eq!(ty["kind"], kind_of(label), "the kind of `{label}`: {ty}");
    assert_eq!(
        ty.get("signed"),
        label.starts_with("int").then_some(&Value::Bool(true)),
        "`signed` of `{label}`: {ty}"
    );
    let bytes = word.to_be_bytes::<32>();
    let bytes = &bytes[named.offset..named.offset + named.length];
    let value = U256::from_be_slice(bytes);
    let signed = ty["kind"] == "number" && ty["signed"] == true;
    if signed && bytes[0] & 0x80 != 0 {
        // Two's complement of `length` bytes: the magnitude is 2^(8 length) - v.
        let modulus = if named.length == 32 {
            U256::ZERO
        } else {
            U256::from(1u8) << (8 * named.length)
        };
        (true, modulus.wrapping_sub(value))
    } else {
        (false, value)
    }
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
    let variable_of = |field: &str| -> &Value {
        fields
            .iter()
            .find(|variable| variable["identifier"] == field)
            .unwrap_or_else(|| panic!("{name}: no field `{field}`"))
    };
    // Every pointer names the bytes that the width of its type calls for.
    for variable in fields {
        named(&name, &resources, variable);
    }

    // 1. Which fields have a pointer, and where it points.
    let with_pointer: Vec<(&str, u64)> = fields
        .iter()
        .filter(|variable| variable.get("pointer").is_some())
        .map(|variable| {
            let pointer = resolve_pointer(&resources, &variable["pointer"]);
            (
                variable["identifier"].as_str().unwrap(),
                pointer["slot"].as_u64().unwrap(),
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
        let variable = variable_of(field);
        let pointer = named(&name, &resources, variable)
            .unwrap_or_else(|| panic!("{name}: `{field}` has no pointer"));
        let (negative, magnitude) = read(
            &pointer,
            stored(pointer.slot),
            resolve_type(&resources, &variable["type"]),
        );
        let word = if negative {
            U256::ZERO.wrapping_sub(magnitude)
        } else {
            magnitude
        };
        assert_eq!(
            word,
            value.word(),
            "{name}: the bytes {}..{} of slot {} that `{field}` advertises",
            pointer.offset,
            pointer.offset + pointer.length,
            pointer.slot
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
    for_each_in_parallel(CASES.iter().collect(), run);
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

/// The values stored through a setter, as the language states them.
enum Values {
    /// An unsigned integer of this many bits.
    Unsigned(u32),
    /// A signed integer of this many bits.
    Signed(u32),
    Bool,
    /// An address: 20 bytes.
    Address,
    /// 32 bytes.
    Bytes32,
}

/// A value as a sign and a magnitude, so that nothing in the comparison depends
/// on how a negative number is laid out in a word.
type Number = (bool, U256);

fn two_pow(bits: u32) -> U256 {
    U256::from(1u8) << bits as usize
}

impl Values {
    /// Boundary values of the type: zero, one, and the largest and smallest
    /// values (for the signed types also minus one), with a value that has only
    /// its highest bit set.
    fn boundaries(&self) -> Vec<Number> {
        let positive = |value: U256| (false, value);
        match *self {
            Values::Unsigned(bits) => vec![
                positive(U256::ZERO),
                positive(U256::from(1u8)),
                positive(two_pow(bits - 1)),
                positive(if bits == 256 {
                    U256::MAX
                } else {
                    two_pow(bits) - U256::from(1u8)
                }),
            ],
            Values::Signed(bits) => vec![
                positive(U256::ZERO),
                positive(U256::from(1u8)),
                (true, U256::from(1u8)),
                positive(two_pow(bits - 1) - U256::from(1u8)),
                (true, two_pow(bits - 1)),
            ],
            Values::Bool => vec![positive(U256::ZERO), positive(U256::from(1u8))],
            Values::Address => vec![
                positive(U256::ZERO),
                positive(U256::from(1u8)),
                positive(two_pow(159)),
                positive(two_pow(160) - U256::from(1u8)),
            ],
            Values::Bytes32 => vec![
                positive(U256::ZERO),
                positive(U256::from(1u8)),
                positive(U256::MAX),
            ],
        }
    }
}

/// The word that the ABI gives a function for `number`: a negative number is
/// sign-extended to 256 bits.
fn abi_word((negative, magnitude): Number) -> U256 {
    if negative {
        U256::ZERO.wrapping_sub(magnitude)
    } else {
        magnitude
    }
}

/// Every integer width, a `bool`, an `address` and a `bytes32` are stored through
/// the contract's own setter at boundary values. The bytes that the field's
/// pointer names, read as its type description says, are the value that was
/// stored, and no other slot holds anything.
#[test]
fn boundary_values_are_found_in_the_bytes_that_the_pointer_names() {
    let dir = repo_root().join("tests/ethdebug/storage-layout");
    let output = compile(&dir, &["--ethdebug"]);
    let resources = output.resources();
    let [_, (runtime_program, runtime)] = output.programs("Narrow");
    let creation = output.bytes("Narrow.bin");
    let fields = runtime_program["context"]["variables"].as_array().unwrap();
    let fields_and_setters: &[(&str, &str, Values)] = &[
        ("u8", "setU8(uint8)", Values::Unsigned(8)),
        ("u16", "setU16(uint16)", Values::Unsigned(16)),
        ("u32", "setU32(uint32)", Values::Unsigned(32)),
        ("u64", "setU64(uint64)", Values::Unsigned(64)),
        ("u128", "setU128(uint128)", Values::Unsigned(128)),
        ("u256", "setU256(uint256)", Values::Unsigned(256)),
        ("flag", "setFlag(bool)", Values::Bool),
        ("owner", "setOwner(address)", Values::Address),
        ("hash", "setHash(bytes32)", Values::Bytes32),
        ("i8", "setI8(int8)", Values::Signed(8)),
        ("i16", "setI16(int16)", Values::Signed(16)),
        ("i32", "setI32(int32)", Values::Signed(32)),
        ("i64", "setI64(int64)", Values::Signed(64)),
        ("i128", "setI128(int128)", Values::Signed(128)),
        ("i256", "setI256(int256)", Values::Signed(256)),
    ];
    assert_eq!(fields.len(), fields_and_setters.len());
    let mut checked = 0;
    for (field, setter, values) in fields_and_setters {
        let variable = fields
            .iter()
            .find(|variable| variable["identifier"] == *field)
            .unwrap_or_else(|| panic!("no field `{field}`"));
        let pointer = named(field, &resources, variable)
            .unwrap_or_else(|| panic!("`{field}` has no pointer"));
        for value in values.boundaries() {
            let mut calls = vec![call_data(setter, &[abi_word(value)])];
            if matches!(values, Values::Bool) && value.1.is_zero() {
                // Zero is what an untouched slot holds. Store one first, so that
                // the zero is a value the program wrote.
                calls.insert(0, call_data(setter, &[U256::from(1u8)]));
            }
            let execution = execute(&creation, &runtime, &calls);
            let word = execution
                .storage
                .get(&pointer.slot)
                .copied()
                .unwrap_or_default();
            assert_eq!(
                read(&pointer, word, resolve_type(&resources, &variable["type"])),
                value,
                "{field}: {} stored through `{setter}`, bytes {}..{} of slot {} = {word:#x}",
                abi_word(value),
                pointer.offset,
                pointer.offset + pointer.length,
                pointer.slot
            );
            // The store reached no other slot.
            let others: Vec<_> = execution
                .storage
                .iter()
                .filter(|(slot, word)| **slot != pointer.slot && !word.is_zero())
                .collect();
            assert!(others.is_empty(), "{field}: other slots hold {others:?}");
            checked += 1;
        }
    }
    println!("{checked} stored values read back through their pointers");
}

/// Parameters and locals are described through the same type table as fields:
/// the parameter `v` of each setter has the description of the type of the
/// field it sets, a signed number for `int8` to `int256` and an unsigned one for
/// the others.
#[test]
fn parameters_have_the_same_number_descriptions_as_fields() {
    fn parameters(resources: &Value, value: &Value, found: &mut Vec<(String, bool)>) {
        match value {
            Value::Object(object) => {
                if object.get("identifier") == Some(&Value::from("v"))
                    && let Some(ty) = object.get("type")
                {
                    let ty = resolve_type(resources, ty);
                    if ty["kind"] == "number" {
                        found.push((
                            ty["label"].as_str().unwrap().to_owned(),
                            ty["signed"] == true,
                        ));
                    }
                }
                object
                    .values()
                    .for_each(|value| parameters(resources, value, found));
            }
            Value::Array(items) => items
                .iter()
                .for_each(|value| parameters(resources, value, found)),
            _ => {}
        }
    }
    let dir = repo_root().join("tests/ethdebug/storage-layout");
    let output = compile(&dir, &["--ethdebug"]);
    let resources = output.resources();
    let [_, (runtime_program, _)] = output.programs("Narrow");
    let mut found = Vec::new();
    parameters(&resources, &runtime_program, &mut found);
    let labels: BTreeSet<&str> = found.iter().map(|(label, _)| label.as_str()).collect();
    assert_eq!(
        labels,
        BTreeSet::from([
            "int8", "int16", "int32", "int64", "int128", "int256", "uint8", "uint16", "uint32",
            "uint64", "uint128", "uint256"
        ])
    );
    for (label, signed) in found {
        assert_eq!(signed, label.starts_with("int"), "{label}");
    }
}

/// The entry of a mapping whose value is an `address` is the 20 bytes at the low
/// end of the slot that the template computes, as a field of that type is; the
/// entry of a mapping of whole words has no byte range.
#[test]
fn a_mapping_entry_of_addresses_names_the_bytes_of_an_address() {
    let dir = repo_root().join("tests/ethdebug/storage-layout");
    let output = compile(&dir, &["--ethdebug"]);
    let creation = output.bytes("Owners.bin");
    let [_, (_, runtime)] = output.programs("Owners");
    let templates = output.resources()["pointers"].clone();
    let owners = &templates["solcore$Owners$owners$entry"]["for"];
    let plain = &templates["solcore$Owners$plain$entry"]["for"];
    assert_eq!(
        (&owners["offset"], &owners["length"]),
        (&12.into(), &20.into())
    );
    assert!(plain.get("offset").is_none() && plain.get("length").is_none());

    let execution = execute(&creation, &runtime, &[call_data("main()", &[])]);
    let stored = |region: &Value| {
        let slot = U256::from_be_slice(&evaluate(&region["slot"], U256::from(5u8)));
        execution.storage.get(&slot).copied().unwrap_or_default()
    };
    let word = stored(owners).to_be_bytes::<32>();
    let (offset, length) = (12, 20);
    assert_eq!(
        U256::from_be_slice(&word[offset..offset + length]),
        U256::from(0x1234u32)
    );
    assert!(word[..offset].iter().all(|byte| *byte == 0));
    assert_eq!(stored(plain), U256::from(7u8));
}

/// The program that the edited-library test compiles: three whole-word fields,
/// each assigned a distinct value.
const EDITED: &str = "pragma solcore;
import * from std;
import * from std.dispatch;

contract Edited {
    a: uint256;
    b: uint256;
    c: uint256;

    function main() public returns (uint256) {
        a = uint256(11);
        b = uint256(22);
        c = uint256(33);
        return a;
    }
}
";

/// A library whose `StorageSize` does not give the slots that adding the sizes of
/// the fields before one would. Debug output compiles, makes the same bytecode as
/// plain compilation, and records no slot that the code does not use: every
/// pointer it writes names a slot that holds the value the program stored in that
/// field. `slots` are the slots that the code of this library gives `a`, `b` and
/// `c`, which the test reads from the contract's storage, and `pointers` are the
/// fields that keep a pointer.
fn compile_with_edited_library(
    name: &str,
    edits: &[(&str, &str)],
    slots: [u64; 3],
    pointers: &[(&str, u64)],
) {
    let std = ethdebug_output::edited_std(name, edits);
    let dir = ethdebug_output::write_program(name, &[("main.sol", EDITED)]);
    let compiled = |flags: &[&str]| {
        ethdebug_output::try_compile_with_std(&dir, flags, &std)
            .unwrap_or_else(|stderr| panic!("{name}: {flags:?} failed: {stderr}"))
    };
    let plain = compiled(&["--bin"]);
    let debug = compiled(&["--ethdebug"]);
    for file in ["Edited.bin", "Edited.bin-runtime"] {
        assert_eq!(
            plain.bytes(file),
            debug.bytes(file),
            "{name}: {file} differs with --ethdebug"
        );
    }
    let creation = debug.bytes("Edited.bin");
    let [_, (program, runtime)] = debug.programs("Edited");
    let execution = execute(&creation, &runtime, &[call_data("main()", &[])]);
    let stored = |slot: u64| {
        execution
            .storage
            .get(&U256::from(slot))
            .copied()
            .unwrap_or_default()
    };
    // What the code of the edited library does.
    for (slot, value) in slots.into_iter().zip([11u8, 22, 33]) {
        assert_eq!(stored(slot), U256::from(value), "{name}: slot {slot}");
    }
    // What debug output says.
    let resources = debug.resources();
    let found: Vec<(String, u64)> = program["context"]["variables"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|variable| {
            let pointer = resolve_pointer(&resources, variable.get("pointer")?);
            Some((
                variable["identifier"].as_str()?.to_owned(),
                pointer["slot"].as_u64()?,
            ))
        })
        .collect();
    assert_eq!(
        found,
        pointers
            .iter()
            .map(|(field, slot)| ((*field).to_owned(), *slot))
            .collect::<Vec<_>>(),
        "{name}: fields with a pointer"
    );
    for (field, slot) in found {
        let value = [("a", 11u8), ("b", 22), ("c", 33)]
            .into_iter()
            .find(|(candidate, _)| *candidate == field)
            .unwrap()
            .1;
        assert_eq!(stored(slot), U256::from(value), "{name}: `{field}`");
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&std);
}

const PAIR: &str = "        let b_sz: word = StorageSize.size(@b);
        return a_sz + b_sz;";

/// The edits are written with `\n` line ends and the library may have been
/// checked out with `\r\n` ones: a passage of several lines is still found.
#[test]
fn edits_of_the_library_find_a_passage_of_several_lines_in_crlf_text() {
    let lf = format!("    function size() {{\n{PAIR}\n    }}\n");
    let crlf = lf.replace('\n', "\r\n");
    let edits: &[(&str, &str)] = &[(PAIR, "        return 0;")];
    let expected = "    function size() {\n        return 0;\n    }\n";
    assert_eq!(ethdebug_output::apply_edits(&lf, edits), expected);
    assert_eq!(ethdebug_output::apply_edits(&crlf, edits), expected);
}

/// The instance for a product adds one to the sum: `b` is at 2 and `c` at 4. Only
/// `a`, whose slot is the size of `()`, keeps a pointer.
#[test]
fn a_library_whose_product_size_is_not_the_sum_gives_no_wrong_slot() {
    compile_with_edited_library(
        "pair-plus-one",
        &[(
            PAIR,
            "        let b_sz: word = StorageSize.size(@b);
        return a_sz + b_sz + 1;",
        )],
        [0, 2, 4],
        &[("a", 0)],
    );
}

/// The instance for a product counts its second type twice, so a product with `()`
/// is as large as its first type, and the first sum that is off is the size of two
/// types: `b` is at 1 and `c` at 3. `a` and `b` keep a pointer, which follow from
/// the size of one type, and `c` has none.
#[test]
fn a_library_whose_product_size_counts_a_type_twice_gives_no_wrong_slot() {
    compile_with_edited_library(
        "pair-second-twice",
        &[(
            PAIR,
            "        let b_sz: word = StorageSize.size(@b);
        return a_sz + b_sz + b_sz;",
        )],
        [0, 1, 3],
        &[("a", 0), ("b", 1)],
    );
}

/// The size of `()` is 3: every slot is 3 higher than the sum, and no field has
/// a pointer.
#[test]
fn a_library_whose_unit_size_is_not_zero_gives_no_wrong_slot() {
    compile_with_edited_library(
        "unit-three",
        &[(
            "    function size(x: Proxy<()>) returns (word) {
        return 0;
    }",
            "    function size(x: Proxy<()>) returns (word) {
        return 3;
    }",
        )],
        [3, 4, 5],
        &[],
    );
}
