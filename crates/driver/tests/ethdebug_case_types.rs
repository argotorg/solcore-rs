//! What `--ethdebug` says about data types of several constructors, checked
//! against the code that runs.
//!
//! A user data type of `n` constructors is described as a variant with `n`
//! cases, numbered in the order of the declaration. The draft leaves where the
//! bytes of the discriminant are to the location of a value, and the compiler
//! stores such a value as nested tags: a word of 0 or 1 at the field's slot, then
//! the tag of the next level, or the payload, from the following slot on (`sum` in
//! `std/StorageGeneric.sol`). The first word of a constructor of index `k` is 0
//! for `k = 0` and 1 for every other one. The tests state both facts and check
//! them:
//!
//! 1. an enumeration of two, three and five constructors in a contract field has
//!    a variant type whose cases are the constructors in order, no pointer, and
//!    takes `n - 1` slots (the field after it is `n - 1` slots further);
//! 2. each constructor, stored through a function of the contract, leaves exactly
//!    the words that the layout above says, and the first word is the number of
//!    the case in the description for two constructors and not for more;
//! 3. no variable whose type is or contains a variant, whatever the number of
//!    cases, has a pointer, and no mapping field whose key or value holds one has
//!    a pointer template, in any fixture of `tests/ethdebug`.

use std::sync::atomic::{AtomicUsize, Ordering};

use revm::primitives::U256;
use serde_json::Value;

#[path = "support/ethdebug_output.rs"]
mod ethdebug_output;

use ethdebug_output::{
    call_data, compile, execute, fixtures, for_each_in_parallel, repo_root, resolve_type,
    variant_variables,
};

/// A contract of the fixture that holds an enumeration in `field`, between the
/// fields `head` and `tail`, and the constructors in the order of the
/// declaration. The contract has a function `set<Constructor>()` for each
/// constructor and `setHead()` and `setTail()`, which store 11 and 77.
struct Enumeration {
    contract: &'static str,
    field: &'static str,
    constructors: &'static [&'static str],
}

const ENUMERATIONS: &[Enumeration] = &[
    Enumeration {
        contract: "Lights",
        field: "light",
        constructors: &["Red", "Green"],
    },
    Enumeration {
        contract: "Dirs",
        field: "dir",
        constructors: &["North", "East", "South"],
    },
    Enumeration {
        contract: "Days",
        field: "day",
        constructors: &["Mon", "Tue", "Wed", "Thu", "Fri"],
    },
];

#[test]
fn an_enumeration_is_a_variant_that_takes_one_slot_fewer_than_it_has_constructors() {
    let output = compile(
        &repo_root().join("tests/ethdebug/case-types"),
        &["--ethdebug"],
    );
    let resources = output.resources();
    let types = &resources["types"];
    for enumeration in ENUMERATIONS {
        let name = enumeration.contract;
        let [_, (runtime, _)] = output.programs(name);
        let variables = runtime["context"]["variables"].as_array().unwrap();
        let variable = |field: &str| -> &Value {
            variables
                .iter()
                .find(|variable| variable["identifier"] == field)
                .unwrap_or_else(|| panic!("{name}: no field `{field}`"))
        };
        let constructors = enumeration.constructors;

        // The type: a variant, one case for each constructor, in order, none with
        // a payload.
        let field = variable(enumeration.field);
        let ty = resolve_type(types, &field["type"]);
        assert_eq!(ty["kind"], "variant", "{name}");
        let cases = ty["cases"].as_array().unwrap();
        assert_eq!(cases.len(), constructors.len(), "{name}");
        for (index, case) in cases.iter().enumerate() {
            assert_eq!(case["name"], constructors[index], "{name}");
            assert_eq!(case["discriminant"], index as u64, "{name}");
            assert!(case.get("payload").is_none(), "{name}");
        }

        // No pointer for the enumeration; the words around it have theirs, and the
        // field after it is `n - 1` slots on.
        assert!(field.get("pointer").is_none(), "{name}: {field}");
        let slot_of = |var: &Value| {
            let pointer = &var["pointer"];
            let region = pointer
                .get("template")
                .and_then(|name| name.as_str())
                .map(|name| &resources["pointers"][name]["for"])
                .unwrap_or(pointer);
            region["slot"].as_u64().unwrap()
        };
        assert_eq!(slot_of(variable("head")), 0, "{name}");
        let size = constructors.len() as u64 - 1;
        assert_eq!(slot_of(variable("tail")), 1 + size, "{name}");
    }
}

#[test]
fn the_first_stored_word_of_an_enumeration_is_the_case_number_only_for_two_constructors() {
    let output = compile(
        &repo_root().join("tests/ethdebug/case-types"),
        &["--ethdebug"],
    );
    let resources = output.resources();
    let types = &resources["types"];
    for enumeration in ENUMERATIONS {
        let name = enumeration.contract;
        let [_, (runtime_program, runtime)] = output.programs(name);
        let creation = output.bytes(&format!("{name}.bin"));
        let constructors = enumeration.constructors;
        let n = constructors.len();
        let field = runtime_program["context"]["variables"]
            .as_array()
            .unwrap()
            .iter()
            .find(|variable| variable["identifier"] == enumeration.field)
            .unwrap();
        let cases = resolve_type(types, &field["type"])["cases"]
            .as_array()
            .unwrap();
        // The field is at slot 1, after `head`, and takes `n - 1` slots.
        let (base, size) = (1u64, n as u64 - 1);
        let call = |function: &str| call_data(&format!("{function}()"), &[]);

        let mut first_is_the_case_number = true;
        for (k, constructor) in constructors.iter().enumerate() {
            let execution = execute(
                &creation,
                &runtime,
                &[
                    call("setHead"),
                    call("setTail"),
                    call(&format!("set{constructor}")),
                ],
            );
            let word = |slot: u64| {
                execution
                    .storage
                    .get(&U256::from(slot))
                    .copied()
                    .unwrap_or_default()
            };
            // Constructor `k` is `k` times the second side of the sum and then the
            // first side, except the last, which has no first side: the first `k`
            // tags are 1 and the tag after them, if there is one, is 0.
            let words: Vec<U256> = (0..size).map(|slot| word(base + slot)).collect();
            let expected: Vec<U256> = (0..size)
                .map(|slot| U256::from(u8::from(slot < k as u64)))
                .collect();
            assert_eq!(words, expected, "{name}: {constructor}");
            // The words around the field are as the program wrote them.
            assert_eq!(word(0), U256::from(11u8), "{name}: {constructor}");
            assert_eq!(word(base + size), U256::from(77u8), "{name}: {constructor}");

            let number = cases[k]["discriminant"].as_u64().unwrap();
            first_is_the_case_number &= word(base) == U256::from(number);
        }
        assert_eq!(first_is_the_case_number, n == 2, "{name}");

        // Storing a later constructor and then the first one leaves the tags of
        // the later one behind: only the first word says which constructor is
        // stored.
        let last = constructors[n - 1];
        let execution = execute(
            &creation,
            &runtime,
            &[
                call(&format!("set{last}")),
                call(&format!("set{}", constructors[0])),
            ],
        );
        let word = |slot: u64| {
            execution
                .storage
                .get(&U256::from(slot))
                .copied()
                .unwrap_or_default()
        };
        let after: Vec<U256> = (0..size).map(|slot| word(base + slot)).collect();
        let stale: Vec<U256> = (0..size)
            .map(|slot| U256::from(u8::from(slot > 0)))
            .collect();
        assert_eq!(after, stale, "{name}: {last} then {}", constructors[0]);
        println!(
            "{name}: {n} constructors, {size} slots; the first stored word is the case number: {}",
            n == 2
        );
    }
}

#[test]
fn no_variable_of_a_type_that_holds_a_variant_has_a_pointer() {
    let (at_most_two, three_or_more, templates) = (
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
    );
    for_each_in_parallel(fixtures(), |(name, dir)| {
        let found = variant_variables(&compile(&dir, &["--ethdebug"]));
        assert!(
            found.with_pointer.is_empty(),
            "{name}: {:?}",
            found.with_pointer
        );
        assert!(
            found.with_template.is_empty(),
            "{name}: {:?}",
            found.with_template
        );
        at_most_two.fetch_add(found.at_most_two, Ordering::Relaxed);
        three_or_more.fetch_add(found.three_or_more, Ordering::Relaxed);
        templates.fetch_add(found.templates, Ordering::Relaxed);
    });
    let (at_most_two, three_or_more, templates) = (
        at_most_two.into_inner(),
        three_or_more.into_inner(),
        templates.into_inner(),
    );
    println!(
        "{at_most_two} variables listed with a variant of at most two cases, {three_or_more} with one of three or more, none with a pointer; {templates} mapping templates, none for a field that holds a variant"
    );
    // The fixtures hold both, and mappings that have a template, or the check
    // says nothing.
    assert!(at_most_two > 0 && three_or_more > 0 && templates > 0);
}
