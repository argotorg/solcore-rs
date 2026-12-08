//! The record of where contract fields are stored, which only debug output
//! reads and which is made only when `SpecializeOptions::record_field_slots`
//! asks for it.

use solcore_specialize::MonoFieldSlots;

use super::*;

fn recording(options: SpecializeOptions) -> SpecializeOptions {
    SpecializeOptions {
        record_field_slots: true,
        ..options
    }
}

fn field_slots(output: &SpecializeOutput<'_>, contract: &str) -> MonoFieldSlots {
    output
        .module
        .items
        .iter()
        .find_map(|item| match item {
            MonoItem::Contract(found) if found.name == contract => Some(found.field_slots.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no contract `{contract}`"))
}

fn evaluated(output: &SpecializeOutput<'_>, contract: &str) -> Vec<Option<u64>> {
    match field_slots(output, contract) {
        MonoFieldSlots::Evaluated(slots) => slots,
        other => panic!("`{contract}` has {other:?}"),
    }
}

/// Specializes `source` twice, as the compiler does with and without debug
/// output, and checks that recording changes nothing but the slots: the
/// diagnostics and every item of the module are the same. Returns the output
/// of the recording run.
fn record_and_compare(source: &str, options: SpecializeOptions) -> SpecializeOutput<'static> {
    let plain = specialize_src_with_std_options(source, options);
    let recorded = specialize_src_with_std_options(source, recording(options));
    assert_eq!(recorded.diagnostics, plain.diagnostics);
    let mut module = recorded.module.clone();
    for item in &mut module.items {
        if let MonoItem::Contract(contract) = item {
            contract.field_slots = MonoFieldSlots::Unrecorded;
        }
    }
    assert_eq!(module, plain.module, "recording changed the module");
    for item in &plain.module.items {
        if let MonoItem::Contract(contract) = item {
            assert_eq!(contract.field_slots, MonoFieldSlots::Unrecorded);
        }
    }
    recorded
}

fn slots_are_recorded_for_each_field_when_asked_and_not_otherwise_body() {
    let output = record_and_compare(
        r#"
pragma solcore;
import * from std;
contract C {
    a: uint256;
    b: bool;
    c: ();
    d: uint256;
    e: (uint256, uint256);
    f: uint256;
    function main() returns (word) { return 0; }
}
"#,
        SpecializeOptions::default(),
    );
    // `()` takes no slot, and a pair of words takes two.
    assert_eq!(
        evaluated(&output, "C"),
        [Some(0), Some(1), Some(2), Some(2), Some(3), Some(5)]
    );
}

fn a_module_that_sees_no_std_class_leaves_the_numbering_to_lowering_body() {
    let output = record_and_compare(
        r#"
pragma solcore;
contract C {
    a: word;
    b: word;
    function main() returns (word) { return 0; }
}
"#,
        SpecializeOptions::default(),
    );
    assert_eq!(field_slots(&output, "C"), MonoFieldSlots::ByDeclaration);
}

fn store_impl(name: &str) -> String {
    format!(
        r#"
impl CanStore<storage<{name}>, {name}> {{
    function store(r: storage<{name}>, v: {name}) returns (()) {{
        let slot: word;
        let value: word;
        match (r) {{
            case storage(x) {{ slot = x; }}
        }}
        match (v) {{
            case {name}(x) {{ value = x; }}
        }}
        assembly {{ sstore(slot, value) }}
    }}
    function load(r: storage<{name}>) returns ({name}) {{
        let slot: word;
        let value: word;
        match (r) {{
            case storage(x) {{ slot = x; }}
        }}
        assembly {{ value := sload(slot) }}
        return {name}(value);
    }}
}}
"#
    )
}

/// A contract of four fields whose second has a type with the `StorageSize`
/// that `size_body` gives, in a program that declares `extra` besides. No code
/// accesses a field.
fn custom_size_source(size_body: &str, extra: &str) -> String {
    format!(
        r#"
pragma solcore;
import * from std;
import * from std.unsigned;
{extra}
enum Bad {{ Bad(word) }}
impl StorageSize<Bad> {{
    function size(x: Proxy<Bad>) returns (word) {{
        {size_body}
    }}
}}
{store}
contract C {{
    first: uint256;
    bad: Bad;
    after: uint256;
    last: uint256;
    function main() returns (word) {{ return 0; }}
}}
"#,
        store = store_impl("Bad")
    )
}

/// A `StorageSize` that evaluation cannot fold gives the fields after the type no
/// slot. The field of the type, which only depends on the fields before it,
/// keeps its own. The program compiles as it does without recording, with no new
/// diagnostic and no new function, and nothing hangs.
fn a_size_that_does_not_fold_costs_the_later_fields_their_slots_and_nothing_else_body() {
    let recursion = "function depth(n: word) returns (word) {
    if (n == 0) { return 0; }
    return depth(n - 1) + 1;
}
function spin(n: word) returns (word) { return spin(n + 1); }";
    let cases = [
        // A loop is left to run time.
        (
            "loops",
            "let total: word = 0;
        for (let i: word = 0; i < 3; i += 1) { total += 1; }
        return total;",
            "",
        ),
        // A statement that reverts when it runs.
        ("reverts", "assembly { revert(0, 0) } return 1;", ""),
        // A checked addition that always overflows reverts with a panic.
        (
            "panics",
            "let big: uint8 = 255;
        let sum: uint8 = big + 1;
        return Typedef.rep(sum);",
            "",
        ),
        // A recursion that exceeds the budget of one evaluation.
        ("exhausts fuel", "return depth(100000);", recursion),
        // A recursion with no end.
        ("recurses forever", "return spin(0);", recursion),
        // A size that reads storage is not a constant.
        (
            "reads storage",
            "let n: word;
        assembly { n := sload(0) }
        return n + 1;",
            "",
        ),
    ];
    for (name, size_body, extra) in cases {
        let source = custom_size_source(size_body, extra);
        let output = record_and_compare(&source, SpecializeOptions::default());
        assert_eq!(
            evaluated(&output, "C"),
            [Some(0), Some(1), None, None],
            "{name}"
        );
    }
}

/// Sizes add modulo 2^256 as the code adds them, so a field after one whose slot
/// is 2^64 or more has a slot again when the sum wraps around. The program
/// stores to `wrapped`, so the evaluation folds the slot of that access: the
/// record keeps the slot only if it is the number that the access folded, and the
/// driver test `Wraps` runs the code to see where it stores.
fn a_slot_that_wraps_around_is_recorded_as_the_code_computes_it_body() {
    let source = format!(
        r#"
pragma solcore;
import * from std;
enum Huge {{ Huge(word) }}
impl StorageSize<Huge> {{
    function size(x: Proxy<Huge>) returns (word) {{ return 0x10000000000000000; }}
}}
{huge_store}
enum Rest {{ Rest(word) }}
impl StorageSize<Rest> {{
    function size(x: Proxy<Rest>) returns (word) {{ return 0 - 0x10000000000000002; }}
}}
{rest_store}
contract C {{
    first: uint256;
    huge: Huge;
    near: uint256;
    rest: Rest;
    wrapped: uint256;
    function main() returns (word) {{
        wrapped = uint256(1);
        return 0;
    }}
}}
"#,
        huge_store = store_impl("Huge"),
        rest_store = store_impl("Rest"),
    );
    let output = record_and_compare(&source, SpecializeOptions::default());
    // `near` is at 1 + 2^64, `rest` at 2 + 2^64, and `wrapped` at 2^256.
    assert_eq!(
        evaluated(&output, "C"),
        [Some(0), Some(1), None, None, Some(0)]
    );
}

/// The first field whose type mentions a type parameter of the contract has the
/// slot that the fields before it give it, and the fields after it have none.
fn the_first_field_of_an_open_type_has_a_slot_and_the_fields_after_it_do_not_body() {
    let output = record_and_compare(
        r#"
pragma solcore;
import * from std;
contract G<t> {
    a: uint256;
    b: mapping(uint256 => t);
    c: uint256;
    function main() returns (word) { return 0; }
}
"#,
        SpecializeOptions::default(),
    );
    assert_eq!(evaluated(&output, "G"), [Some(0), Some(1), None]);
}

/// One field's evaluation cannot starve another's. The size of a `Hog` type pays
/// for large multiplications out of the work budget of the module's large
/// literals, which one evaluation could spend and leave too little for the next.
/// The budget is 800 and one `Hog` costs between 350 and 400 (the sizes of two
/// of them in one product do not fit with a budget of 700), so the product of two
/// fits, and the sizes of three fit only when each is folded with a budget of
/// its own.
fn each_size_is_folded_with_a_work_budget_of_its_own_body() {
    let hogs = ["Hog1", "Hog2", "Hog3"].map(|name| {
        format!(
            "enum {name} {{ {name}(word) }}
impl StorageSize<{name}> {{
    function size(x: Proxy<{name}>) returns (word) {{ return wordFromInteger(square(12, 2)) + 1; }}
}}
{}",
            store_impl(name)
        )
    });
    let source = format!(
        r#"
pragma solcore;
import * from std;
function square(comptime n: integer, comptime value: integer) returns (comptime<integer>) {{
    if (integerLt(n, 1)) {{ return value; }}
    else {{ return square(integerSub(n, 1), integerMul(value, value)); }}
}}
{hogs}
contract C {{
    one: Hog1;
    two: Hog2;
    three: Hog3;
    last: uint256;
    function main() returns (word) {{ return 0; }}
}}
"#,
        hogs = hogs.join("\n")
    );
    let options = SpecializeOptions {
        eval_fuel: 800,
        ..SpecializeOptions::default()
    };
    let output = record_and_compare(&source, options);
    assert_eq!(
        evaluated(&output, "C"),
        [Some(0), Some(1), Some(2), Some(3)]
    );
}

// Each test runs in a thread with a large stack: evaluating a deep recursion
// needs more than the default.

#[test]
fn slots_are_recorded_for_each_field_when_asked_and_not_otherwise() {
    solcore_test_utils::run_in_large_stack(
        slots_are_recorded_for_each_field_when_asked_and_not_otherwise_body,
    );
}

#[test]
fn a_module_that_sees_no_std_class_leaves_the_numbering_to_lowering() {
    solcore_test_utils::run_in_large_stack(
        a_module_that_sees_no_std_class_leaves_the_numbering_to_lowering_body,
    );
}

#[test]
fn a_size_that_does_not_fold_costs_the_later_fields_their_slots_and_nothing_else() {
    solcore_test_utils::run_in_large_stack(
        a_size_that_does_not_fold_costs_the_later_fields_their_slots_and_nothing_else_body,
    );
}

#[test]
fn a_slot_that_wraps_around_is_recorded_as_the_code_computes_it() {
    solcore_test_utils::run_in_large_stack(
        a_slot_that_wraps_around_is_recorded_as_the_code_computes_it_body,
    );
}

#[test]
fn the_first_field_of_an_open_type_has_a_slot_and_the_fields_after_it_do_not() {
    solcore_test_utils::run_in_large_stack(
        the_first_field_of_an_open_type_has_a_slot_and_the_fields_after_it_do_not_body,
    );
}

#[test]
fn each_size_is_folded_with_a_work_budget_of_its_own() {
    solcore_test_utils::run_in_large_stack(each_size_is_folded_with_a_work_budget_of_its_own_body);
}

#[test]
fn a_contract_with_no_or_one_field_has_the_slots_it_has() {
    solcore_test_utils::run_in_large_stack(
        a_contract_with_no_or_one_field_has_the_slots_it_has_body,
    );
}

#[test]
fn a_storage_annotation_in_a_program_is_not_taken_for_a_field_access() {
    solcore_test_utils::run_in_large_stack(
        a_storage_annotation_in_a_program_is_not_taken_for_a_field_access_body,
    );
}

/// A contract with no field has nothing to record, and one with a single field
/// has its slot, the size of `()`.
fn a_contract_with_no_or_one_field_has_the_slots_it_has_body() {
    let output = record_and_compare(
        r#"
pragma solcore;
import * from std;
contract None {
    function main() returns (word) { return 0; }
}
contract One {
    only: uint256;
    function main() returns (word) { return 0; }
}
"#,
        SpecializeOptions::default(),
    );
    assert_eq!(evaluated(&output, "None"), []);
    assert_eq!(evaluated(&output, "One"), [Some(0)]);
}

/// A program may annotate the call of a function as a `storage` reference too.
/// It is not an access to a field, and what it folds to is not a slot of the
/// contract: `helper` returns the reference for slot 5 and takes the proxy of
/// `()`, the type whose size is the slot of the first field, which is 0. The
/// record keeps its slots. This does not reach the check that the access of a
/// field has `word` for the type of the size call: the call of `helper` does not
/// fold to a number (a data constructor is not one), and the same program
/// compiles to the same slots with that check taken out. Nothing in the language
/// was found that gives a user annotation a number that is known, since an
/// annotation must have the type of what it annotates.
fn a_storage_annotation_in_a_program_is_not_taken_for_a_field_access_body() {
    let output = record_and_compare(
        r#"
pragma solcore;
import * from std;
function helper(p: Proxy<()>) returns (storage<uint256>) {
    return storage(5);
}
contract C {
    a: uint256;
    b: uint256;
    c: uint256;
    function main() returns (word) {
        let by_hand: storage<uint256> = helper(@()) : storage<uint256>;
        c = uint256(1);
        return 0;
    }
}
"#,
        SpecializeOptions::default(),
    );
    assert_eq!(evaluated(&output, "C"), [Some(0), Some(1), Some(2)]);
}
