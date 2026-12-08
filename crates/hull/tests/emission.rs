use std::path::{Path, PathBuf};

use dir_test::{Fixture, dir_test};
use solcore_hull::{
    CheckDiagnosticKind, EmitDiagnosticKind, EmitOptions, EmitOutput, Program,
    check_program_with_db, emit_module, pretty_program,
};
use solcore_test_utils::run_in_large_stack;

mod support;
use support::{TestDb, hull_function, specialize_fixture, specialize_src};

#[derive(Default)]
struct FixtureOptions {
    memory_name: Option<String>,
    emit_dispatcher_comments: bool,
    remove_runtime_main: bool,
}

fn with_emission(
    fixture: Fixture<&str>,
    options: FixtureOptions,
    check: impl FnOnce(&'static TestDb, EmitOutput<'static>) + Send + 'static,
) {
    let path = PathBuf::from(fixture.path())
        .canonicalize()
        .expect("emission source");
    run_in_large_stack(move || {
        let (db, mut output) = match options.memory_name {
            Some(name) => {
                let source = std::fs::read_to_string(&path).expect("emission source");
                specialize_src(&name, &source)
            }
            None => specialize_fixture(&path),
        };
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        if options.remove_runtime_main {
            for item in &mut output.module.items {
                if let specialize::MonoItem::Contract(contract) = item {
                    contract.entries.retain(|entry| {
                        !matches!(entry, specialize::MonoEntry::RuntimeMain { .. })
                    });
                }
            }
        }
        let emitted = emit_module(
            db,
            &output.module,
            EmitOptions {
                emit_dispatcher_comments: options.emit_dispatcher_comments,
            },
        );
        check(db, emitted);
    });
}

fn assert_emission_diagnostics(emitted: &EmitOutput<'_>, allow_dispatch: bool) {
    let unexpected = emitted
        .diagnostics
        .iter()
        .filter(|diagnostic| {
            !(allow_dispatch
                && matches!(
                    diagnostic.kind,
                    EmitDiagnosticKind::UnsupportedDispatchEntry { .. }
                ))
        })
        .collect::<Vec<_>>();
    assert!(unexpected.is_empty(), "{unexpected:?}");
}

fn assert_check_diagnostics(db: &TestDb, program: &Program<'_>, allow_type_mismatches: bool) {
    let diagnostics = check_program_with_db(db, program);
    let unexpected = diagnostics
        .iter()
        .filter(|diagnostic| {
            !(allow_type_mismatches
                && matches!(
                    diagnostic.kind,
                    CheckDiagnosticKind::ExprAnnotationMismatch { .. }
                        | CheckDiagnosticKind::TypeMismatch { .. }
                ))
        })
        .collect::<Vec<_>>();
    assert!(unexpected.is_empty(), "{unexpected:?}");
}

fn assert_contains_in_order(text: &str, needles: &[&str]) {
    let mut remaining = text;
    for needle in needles {
        remaining = remaining
            .split_once(needle)
            .unwrap_or_else(|| panic!("missing ordered {needle:?}:\n{text}"))
            .1;
    }
}
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "copytomem.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "undefined.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "yul-return.sol")]
fn terminal_yul_preserves_terminators(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            let check_diagnostics = format!("{:?}", check_program_with_db(db, &emitted.program));
            assert!(
                !check_diagnostics.contains("MissingTerminator"),
                "{check_diagnostics}"
            );
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "for-break.sol")]
fn corpus_control_flow_for_break(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            let emission_diagnostics = format!("{:?}", emitted.diagnostics);
            assert!(
                !emission_diagnostics
                    .contains("UnsupportedMonoConstruct { construct: \"for loop\" }"),
                "{emission_diagnostics}"
            );
            assert!(
                !emission_diagnostics
                    .contains("UnsupportedMonoConstruct { construct: \"loop control\" }"),
                "{emission_diagnostics}"
            );
            let check_diagnostics = format!("{:?}", check_program_with_db(db, &emitted.program));
            assert!(
                !check_diagnostics.contains("ExpectedBool"),
                "{check_diagnostics}"
            );
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("for ("), "{hull}");
            assert!(hull.contains("break"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/dispatch", glob: "basic.sol")]
fn corpus_dispatch_basic(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("basic_C_main_"), "{hull}");
            assert!(hull.contains("dispatch_selector_matches"), "{hull}");
            assert!(hull.contains("std_abi_decode_d"), "{hull}");
            assert!(hull.contains("$calldata_"), "{hull}");
            assert!(hull.contains("memory_"), "{hull}");
            assert!(hull.contains("string_"), "{hull}");
            assert!(hull.contains("opcodes_mcopy"), "{hull}");
            assert!(!hull.contains("dispatch_ret12_abi_head0_offset"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "032simplejoin.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "034cojoin.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "043fstsnd.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "PeanoMatch.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "listid.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "encoder1.sol")]
fn corpus_layouts_emit_and_check(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "033join.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "Ackermann.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "Logic.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "Option.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "dot-pattern-nested-constructor.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "false-redundant-warning.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "option2.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "super-class.sol")]
fn corpus_matches_preserve_bindings(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, true);
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "038food0.sol")]
fn corpus_matches_038food0(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(
            hull.contains("function 038food0_FoodContract_main"),
            "{hull}"
        );
        assert!(hull.contains("return 42"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "039food.sol")]
fn corpus_matches_039food(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(
            hull.contains("function 039food_FoodContract_main"),
            "{hull}"
        );
        assert!(hull.contains("return 42"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/cases", glob: "mptc-multi-instance.sol")]
fn corpus_matches_mptc_multi_instance(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        let check_diagnostics = format!("{:?}", check_program_with_db(db, &emitted.program));
        assert!(
            !check_diagnostics.contains("UndefinedVariable { name: \"$alt"),
            "{check_diagnostics}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "00answer.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "01id.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "022add.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "024arith.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "031maybe.sol")]
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "047rgb.sol")]
fn specialization_corpus_emits_and_checks(fixture: Fixture<&str>) {
    let source_name = format!(
        "spec/{}",
        Path::new(fixture.path())
            .file_stem()
            .unwrap()
            .to_str()
            .unwrap()
    );
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some(source_name),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../parser/tests/fixtures/corpus/ok/test/examples/spec", glob: "120basicCounter.sol")]
fn corpus_storage_120basic_counter(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            let emission_diagnostics = format!("{:?}", emitted.diagnostics);
            assert!(
                !emission_diagnostics
                    .contains("UnsupportedMonoConstruct { construct: \"field access\" }"),
                "{emission_diagnostics}"
            );
            assert!(
                !emission_diagnostics
                    .contains("UnsupportedMonoConstruct { construct: \"index access\" }"),
                "{emission_diagnostics}"
            );
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("sload") || hull.contains("sstore"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/closures/and_runtime_lhs_closure_rhs", glob: "main.sol")]
fn regressions_closures_and_runtime_lhs_closure_rhs(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/closures/and_runtime_lhs_closure_rhs_baseline", glob: "main.sol")]
fn regressions_closures_and_runtime_lhs_closure_rhs_baseline(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/../../tests/e2e/closure-parameters", glob: "main.sol")]
fn regressions_closures_function_typed_parameters(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/dispatch/array-public-return", glob: "main.sol")]
fn regressions_dispatch_array_public_return(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        // `T[]` returns are dispatchable, so no entry may be skipped.
        assert_emission_diagnostics(&emitted, false);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("ABIEncode"), "{hull}");
        assert_contains_in_order(
            &hull,
            &[
                "let elements : word",
                "for (",
                "value := IndexAccess_get",
                "newTail := ABIEncode_encodeInto",
                "return newTail",
            ],
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/dispatch/dispatch_word", glob: "main.sol")]
fn regressions_dispatch_dispatch_word(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("dispatch_word".to_owned()),
            emit_dispatcher_comments: true,
            remove_runtime_main: true,
        },
        |db, emitted| {
            let emission_diagnostics = format!("{:?}", emitted.diagnostics);
            assert!(
                emission_diagnostics.contains("DispatcherDeferred { contract: \"C\" }"),
                "{emission_diagnostics}"
            );
            let hull = pretty_program(db, &emitted.program);
            assert!(!hull.contains("calldataload(0)"), "{hull}");
            assert!(!hull.contains("dispatch_selector"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/dispatch/std_address_dispatch", glob: "main.sol")]
fn regressions_dispatch_std_address_dispatch(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("ABIDecode_decode_d"), "{hull}");
            assert!(hull.contains("$ABIDecoder_"), "{hull}");
            assert!(hull.contains("address_"), "{hull}");
            assert!(hull.contains("(160, raw)"), "{hull}");
            assert!(
                hull.contains("0x7cc04fa7") || hull.contains(&0x7cc04fa7_u32.to_string()),
                "{hull}"
            );
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/dispatch/std_fallback_dispatch", glob: "main.sol")]
fn regressions_dispatch_std_fallback_dispatch(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("stop()"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/evaluation/eval_if_asm_assignment", glob: "main.sol")]
fn regressions_evaluation_eval_if_asm_assignment(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "main_IfAsm_f_");
        assert!(function0.contains("x := 5"), "{function0}");
        assert!(function0.contains("return x"), "{function0}");
        assert!(!function0.contains("return 1"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/evaluation/eval_match_asm_assignment", glob: "main.sol")]
fn regressions_evaluation_eval_match_asm_assignment(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "main_MatchAsm_g_");
        assert!(function0.contains("x := 5"), "{function0}");
        assert!(function0.contains("return x"), "{function0}");
        assert!(!function0.contains("return 1"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/evaluation/eval_return_unknown_abort", glob: "main.sol")]
fn regressions_evaluation_eval_return_unknown_abort(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "main_RetUnknown_get_");
        assert!(function0.contains("_pick_"), "{function0}");
        assert!(!function0.contains("return 0"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/dwarves_runtime_shape", glob: "main.sol")]
fn regressions_matches_dwarves_runtime_shape(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("dwarves_runtime_shape".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert_contains_in_order(
                &hull,
                &[
                    "/* Doc */",
                    "return 1",
                    "/* Grumpy */",
                    "return 2",
                    "/* Sleepy */",
                    "return 3",
                    "/* Bashful */",
                    "return 4",
                    "/* Happy */",
                    "return 5",
                    "return 0",
                ],
            );
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/equal_literal_spellings", glob: "main.sol")]
fn regressions_matches_equal_literal_spellings(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "main_C_pick_");
        assert!(function0.contains("return 111"), "{function0}");
        assert!(function0.contains("return 333"), "{function0}");
        assert!(!function0.contains("return 222"), "{function0}");
        assert_eq!(
            function0
                .lines()
                .filter(|line| line.trim_start().starts_with("42 "))
                .count(),
            1,
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/food0_runtime_shape", glob: "main.sol")]
fn regressions_matches_food0_runtime_shape(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("food0_runtime_shape".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert_contains_in_order(
                &hull,
                &[
                    "/* Red */",
                    "/* Curry */",
                    "return 1",
                    "/* Green */",
                    "/* Beans */",
                    "return 42",
                ],
            );
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/match_call_default_binding", glob: "main.sol")]
fn regressions_matches_match_call_default_binding(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("match_call_default_binding".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            let function0 = hull_function(&hull, "_main_");
            assert!(function0.contains("$match_scrutinee"), "{function0}");
            assert_eq!(function0.matches("_read_").count(), 1, "{function0}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/match_call_wildcard", glob: "main.sol")]
fn regressions_matches_match_call_wildcard(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("match_call_wildcard".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            let function0 = hull_function(&hull, "_main_");
            assert!(function0.contains("$match_scrutinee"), "{function0}");
            assert_eq!(function0.matches("_read_").count(), 1, "{function0}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/wildcard_after_ctor", glob: "main.sol")]
fn regressions_matches_wildcard_after_ctor(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("wildcard_after_ctor".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert_contains_in_order(&hull, &["/* B */", "return 2", "return 9"]);
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/matches/word_literal_wrap", glob: "main.sol")]
fn regressions_matches_word_literal_wrap(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("Add_add_d"), "{hull}");
        assert!(hull.contains("$word(1,"), "{hull}");
        assert!(
            !hull.contains(
                "115792089237316195423570985008687907853269984665640564039457584007913129639936"
            ),
            "{hull}"
        );
        assert!(
            !hull.contains(
                "115792089237316195423570985008687907853269984665640564039457584007913129639937"
            ),
            "{hull}"
        );
        let function0 = hull_function(&hull, "main_C_pick_");
        assert_contains_in_order(
            function0,
            &[
                "match<word>",
                "0 ",
                "return 10",
                "1 ",
                "return 11",
                "return 12",
            ],
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/all_compound", glob: "main.sol")]
fn regressions_operators_all_compound(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert!(function0.contains("return 3"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/custom_bit_not", glob: "main.sol")]
fn regressions_operators_custom_bit_not(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert!(function0.contains("return 42"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/custom_uint_add", glob: "main.sol")]
fn regressions_operators_custom_uint_add(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("42"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/meters_add", glob: "main.sol")]
fn regressions_operators_meters_add(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("3"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/meters_ord", glob: "main.sol")]
fn regressions_operators_meters_ord(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("42"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/operators/word_add", glob: "main.sol")]
fn regressions_operators_word_add(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("3"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/scope/for_initializer_scope", glob: "main.sol")]
fn regressions_scope_for_initializer_scope(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("for_initializer_scope".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            let function0 = hull_function(&hull, "_main_");
            assert_contains_in_order(function0, &["for", "return sload(0)"]);
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/scope/if_branch_let_scope", glob: "main.sol")]
fn regressions_scope_if_branch_let_scope(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_f_");
        assert!(!function0.contains("$if_local"), "{function0}");
        assert!(!function0.contains("std_and_"), "{function0}");
        assert_contains_in_order(
            function0,
            &["match", "let x", "x := 7", "return CanStore_load_"],
        );
        let region0 = function0;
        assert_contains_in_order(region0, &["if<", "flag then", "inr<", "else", "inl<"]);
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/scope/shadowing_let_initializer", glob: "main.sol")]
fn regressions_scope_shadowing_let_initializer(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("shadowing_let_initializer".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            let function0 = hull_function(&hull, "_main_");
            assert_contains_in_order(
                function0,
                &[
                    "$let_init",
                    "sload(0)",
                    "let balance",
                    "balance := $let_init",
                    "return balance",
                ],
            );
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/scope/std_and_match_binders", glob: "main.sol")]
fn regressions_scope_std_and_match_binders(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "std_and_");
        assert_contains_in_order(
            function0,
            &[
                "let $match_bind",
                "$match_bind",
                ":= y",
                "let y",
                "y := $match_bind",
            ],
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/aliased_mapping_field", glob: "main.sol")]
fn regressions_storage_aliased_mapping_field(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("function __solcore_storage_hash2"), "{hull}");
        assert!(hull.contains("__solcore_storage_hash2("), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/custom_contract_field_offset", glob: "main.sol")]
fn regressions_storage_custom_contract_field_offset(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "function main_C_setAndGet_");
        assert!(function0.contains(":= 7"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/effectful_contract_field_offset", glob: "main.sol")]
fn regressions_storage_effectful_contract_field_offset(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "function main_C_bump_");
        assert_eq!(
            function0.matches("StorageSize_size_").count(),
            2,
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/eval_stale_storage_call", glob: "main.sol")]
fn regressions_storage_eval_stale_storage_call(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("eval_stale_storage_call".to_owned()),
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, true);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            let function0 = hull_function(&hull, "_main_");
            assert!(!function0.contains("return 7"), "{function0}");
            assert_contains_in_order(function0, &["sstore(0,", "_setx_", "return sload(0)"]);
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/eval_storage_writer_direct", glob: "main.sol")]
fn regressions_storage_eval_storage_writer_direct(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("sstore("), "{hull}");
        let function0 = hull_function(&hull, "_main_");
        assert!(function0.contains("_setv_"), "{function0}");
        assert!(function0.contains("return CanStore_load_"), "{function0}");
        assert!(function0.contains("(0)"), "{function0}");
        assert!(!function0.contains("return 9"), "{function0}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/eval_storage_writer_mapping", glob: "main.sol")]
fn regressions_storage_eval_storage_writer_mapping(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("sstore("), "{hull}");
        let function0 = hull_function(&hull, "_main_");
        assert!(function0.contains("_set_"), "{function0}");
        assert!(function0.contains("CanStore_load_"), "{function0}");
        assert!(
            function0.contains("(__solcore_storage_hash2(0, 1))"),
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/mapping_value_read", glob: "main.sol")]
fn regressions_storage_mapping_value_read(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("mapping_value_read".to_owned()),
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("__solcore_storage_mapping_value"), "{hull}");
            assert!(hull.contains("0x6e128399"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/mapping_value_store", glob: "main.sol")]
fn regressions_storage_mapping_value_store(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            memory_name: Some("mapping_value_store".to_owned()),
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("__solcore_storage_mapping_value"), "{hull}");
            assert!(hull.contains("0x6e128399"), "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/storage_index_bit_not_compound", glob: "main.sol")]
fn regressions_storage_storage_index_bit_not_compound(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert_eq!(
            function0
                .matches("main_StorageIndexBitNotCompound_next_")
                .count(),
            1,
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/storage_index_compound", glob: "main.sol")]
fn regressions_storage_storage_index_compound(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert_eq!(
            function0.matches("main_StorageIndexCompound_next_").count(),
            2,
            "{function0}"
        );
        assert_contains_in_order(
            function0,
            &[
                ":= __solcore_storage_hash2(1, main_StorageIndexCompound_next_",
                "CanStore_store_",
                "($storage_index_slot_",
                ", Add_add_",
                "(CanStore_load_",
                "($storage_index_slot_",
                ", main_StorageIndexCompound_next_",
            ],
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/storage_index_div_compound", glob: "main.sol")]
fn regressions_storage_storage_index_div_compound(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert_eq!(
            function0
                .matches("main_StorageIndexBinaryCompound_next_")
                .count(),
            2,
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/storage_index_mul_compound", glob: "main.sol")]
fn regressions_storage_storage_index_mul_compound(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert_eq!(
            function0
                .matches("main_StorageIndexBinaryCompound_next_")
                .count(),
            2,
            "{function0}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/storage/storage_index_order", glob: "main.sol")]
fn regressions_storage_storage_index_order(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        let function0 = hull_function(&hull, "_main_");
        assert_eq!(
            function0.matches("main_StorageIndexOrder_next_").count(),
            2,
            "{function0}"
        );
        assert_contains_in_order(
            function0,
            &[
                "$storage_index_slot_",
                ":= __solcore_storage_hash2(1, main_StorageIndexOrder_next_",
                "CanStore_store_",
                "($storage_index_slot_",
                ", main_StorageIndexOrder_next_",
            ],
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/contract_string_materializers", glob: "main.sol")]
fn regressions_strings_contract_string_materializers(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("object \"ADeploy\""), "{hull}");
            assert_eq!(hull.matches("function __strlit_0").count(), 2, "{hull}");
            let region0 = hull
                .split_once("object \"A\"")
                .expect("region start")
                .1
                .split_once("object \"BDeploy\"")
                .expect("region end")
                .0;
            assert!(region0.contains("function __strlit_0"), "{region0}");
            let region1 = hull.split_once("object \"B\"").expect("region start").1;
            assert!(region1.contains("function __strlit_0"), "{region1}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/let_revert_literal", glob: "main.sol")]
fn regressions_strings_let_revert_literal(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("revertLit \"let-initializer\""), "{hull}");
        assert!(!hull.contains("0x6e128399"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/nested_revert_literal", glob: "main.sol")]
fn regressions_strings_nested_revert_literal(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("revertLit \"nested\""), "{hull}");
        assert!(hull.contains("then (__revertlit_0()) else (())"), "{hull}");
        assert!(!hull.contains("0x6e128399"), "{hull}");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/objectless_string_materializer", glob: "main.sol")]
fn regressions_strings_objectless_string_materializer(fixture: Fixture<&str>) {
    with_emission(
        fixture,
        FixtureOptions {
            emit_dispatcher_comments: true,
            ..FixtureOptions::default()
        },
        |db, emitted| {
            assert_emission_diagnostics(&emitted, false);
            assert_check_diagnostics(db, &emitted.program, false);
            let hull = pretty_program(db, &emitted.program);
            assert!(hull.contains("p := mload(0x40)"), "{hull}");
            assert!(hull.contains("mstore(p, 5)"), "{hull}");
            assert!(
                hull.contains("0x616c706861000000000000000000000000000000000000000000000000000000"),
                "{hull}"
            );
            assert!(hull.contains("mstore(0x40, add(p, 64))"), "{hull}");
            assert_eq!(hull.matches("function __strlit_").count(), 2, "{hull}");
            assert_eq!(hull.matches("function __strlit_0").count(), 1, "{hull}");
            assert_eq!(hull.matches("__strlit_0()").count(), 2, "{hull}");
        },
    );
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/revert_literal", glob: "main.sol")]
fn regressions_strings_revert_literal(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        assert_check_diagnostics(db, &emitted.program, false);
        let hull = pretty_program(db, &emitted.program);
        assert!(hull.contains("revertLit \"fallback-was-called\""), "{hull}");
        assert!(!hull.contains("0x6e128399"), "{hull}");
    });
}

/// Number of leading spaces of an origin listing line.
fn listing_indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The lines below the header of the listed function whose name starts with
/// `name_prefix`, up to the next node at the header's depth or above.
fn listing_function<'a>(listing: &'a str, name_prefix: &str) -> Vec<&'a str> {
    let lines = listing.lines().collect::<Vec<_>>();
    let header = lines
        .iter()
        .position(|line| {
            line.trim_start()
                .strip_prefix("fn ")
                .is_some_and(|rest| rest.starts_with(name_prefix))
        })
        .unwrap_or_else(|| panic!("missing listed function {name_prefix:?}\n{listing}"));
    let depth = listing_indent(lines[header]);
    lines[header + 1..]
        .iter()
        .copied()
        .take_while(|line| listing_indent(line) > depth)
        .collect()
}

/// The `start-end` range of a listing line that ends in a range and a file.
fn listing_range(line: &str) -> (usize, usize) {
    let range = line
        .split_whitespace()
        .rev()
        .nth(1)
        .unwrap_or_else(|| panic!("listing line without a range: {line:?}"));
    let (start, end) = range
        .split_once('-')
        .unwrap_or_else(|| panic!("listing line without a range: {line:?}"));
    (
        start.parse().expect("range start"),
        end.parse().expect("range end"),
    )
}

/// The range of the word literal `value` in `function`, and the range of the
/// statement that holds it.
fn literal_and_statement(function: &[&str], value: &str) -> ((usize, usize), (usize, usize)) {
    let literal = function
        .iter()
        .position(|line| line.trim_start().starts_with(&format!("E word {value} ")))
        .unwrap_or_else(|| panic!("missing literal {value}:\n{}", function.join("\n")));
    let statement = function[..literal]
        .iter()
        .rposition(|line| {
            listing_indent(line) < listing_indent(function[literal])
                && line.trim_start().starts_with("S ")
        })
        .expect("a literal sits inside a statement");
    (
        listing_range(function[literal]),
        listing_range(function[statement]),
    )
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/locations/folded_value", glob: "main.sol")]
fn locations_folded_value_is_located_at_the_request(fixture: Fixture<&str>) {
    let source = fixture.content().to_string();
    with_emission(fixture, FixtureOptions::default(), move |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        let listing = solcore_hull::origin_listing(db, &emitted.program);

        // Fires: `outer()` folds to the literal in `inner`. The literal is
        // located at the call that asked for it, inside its statement.
        let folded = listing_function(&listing, "main_C_folded_");
        let (literal, statement) = literal_and_statement(&folded, "42");
        assert_eq!(&source[literal.0..literal.1], "outer()", "{listing}");
        assert!(
            statement.0 <= literal.0 && literal.1 <= statement.1,
            "{literal:?} is outside {statement:?}\n{listing}"
        );

        // Silent: a literal written in the statement keeps its own range.
        let direct = listing_function(&listing, "main_C_direct_");
        let (literal, statement) = literal_and_statement(&direct, "7");
        assert_eq!(&source[literal.0..literal.1], "7", "{listing}");
        assert!(
            statement.0 <= literal.0 && literal.1 <= statement.1,
            "{literal:?} is outside {statement:?}\n{listing}"
        );
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/locations/closure_capture", glob: "main.sol")]
fn locations_capture_bindings_are_located_at_the_lambda(fixture: Fixture<&str>) {
    let source = fixture.content().to_string();
    with_emission(fixture, FixtureOptions::default(), move |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        let listing = solcore_hull::origin_listing(db, &emitted.program);

        // Fires: each capture binding has the range of a lifted lambda, which
        // is the text of a `lam` expression.
        let lambdas = listing
            .lines()
            .filter(|line| line.trim_start().starts_with("fn __lambda"))
            .map(listing_range)
            .collect::<Vec<_>>();
        assert_eq!(lambdas.len(), 2, "{listing}");
        let capturing = listing_function(&listing, "main_C_capturing_");
        let captures = capturing
            .iter()
            .filter(|line| line.trim_start().starts_with("S let $captured"))
            .map(|line| listing_range(line))
            .collect::<Vec<_>>();
        assert_eq!(captures.len(), 2, "{}", capturing.join("\n"));
        for range in captures {
            assert!(lambdas.contains(&range), "{range:?} in {lambdas:?}");
            assert!(source[range.0..range.1].starts_with("lam "), "{range:?}");
        }

        // Silent: a lambda without a capture needs no capture binding.
        let plain = listing_function(&listing, "main_C_plain_");
        assert!(
            plain.iter().all(|line| !line.contains("$captured")),
            "{}",
            plain.join("\n")
        );
    });
}

/// Every listed function whose name starts with `prefix`, and each of its
/// statements, has the generated reason `reason`.
fn assert_helpers_are_generated(listing: &str, prefix: &str, reason: &str) {
    let marker = format!(" gen {reason} ");
    let names = listing
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("fn "))
        .filter(|rest| rest.starts_with(prefix))
        .filter_map(|rest| rest.split_whitespace().next())
        .collect::<Vec<_>>();
    assert!(!names.is_empty(), "no `{prefix}` helper\n{listing}");
    for name in names {
        let header = listing
            .lines()
            .find(|line| line.trim_start().starts_with(&format!("fn {name} ")))
            .expect("listed function");
        assert!(header.contains(&marker), "{header}\n{listing}");
        let function = listing_function(listing, name);
        let statements = function
            .iter()
            .filter(|line| line.trim_start().starts_with("S "))
            .collect::<Vec<_>>();
        assert!(!statements.is_empty(), "{name}\n{listing}");
        for statement in statements {
            assert!(statement.contains(&marker), "{statement}\n{listing}");
        }
    }
}

/// The statements of the listed function whose name starts with `prefix` are
/// source: written code is not marked as generated.
fn assert_statements_are_source(listing: &str, prefix: &str) {
    let function = listing_function(listing, prefix);
    let statements = function
        .iter()
        .filter(|line| line.trim_start().starts_with("S "))
        .collect::<Vec<_>>();
    assert!(!statements.is_empty(), "{prefix}\n{listing}");
    for statement in statements {
        assert!(statement.contains(" src "), "{statement}\n{listing}");
    }
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/objectless_string_materializer", glob: "main.sol")]
fn locations_string_literal_helpers_are_generated(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        assert_helpers_are_generated(&listing, "__strlit_", "literal");
    });
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/strings/nested_revert_literal", glob: "main.sol")]
fn locations_revert_literal_helpers_are_generated(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        assert_helpers_are_generated(&listing, "__revertlit_", "literal");
    });
}

/// The function that a join of function values calls is made by the compiler for
/// the choice, and the choice is a whole statement: the function and everything
/// in it are generated code, not the text of that statement. The function that
/// makes the choice is written code.
#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/locations/function_choice", glob: "main.sol")]
fn locations_function_choice_dispatchers_are_generated(fixture: Fixture<&str>) {
    let source = fixture.content().to_string();
    with_emission(fixture, FixtureOptions::default(), move |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        assert_helpers_are_generated(&listing, "__dispatch", "function-choice");
        // The context of the dispatcher is the text of the choice.
        let header = listing
            .lines()
            .find(|line| line.trim_start().starts_with("fn __dispatch"))
            .expect("a dispatcher");
        assert_eq!(
            listing_text(&source, header),
            "let f: function (uint256) returns (uint256) = flag ? inc : dbl;",
            "{listing}"
        );
        // Silent: the function that makes the choice is written code.
        assert_statements_are_source(&listing, "main_C_chosen_");
    });
}

/// Struct field getters and setters are shared per struct type and field, so
/// they are generated code: no field access owns them.
#[dir_test(dir: "$CARGO_MANIFEST_DIR/../../tests/e2e/struct-load-once", glob: "main.sol")]
fn locations_struct_accessors_are_generated(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        assert_helpers_are_generated(&listing, "struct_get_", "derived");
        assert_helpers_are_generated(&listing, "struct_set_", "derived");
        // Silent: the functions that use the accessors are written code.
        assert_statements_are_source(&listing, "main_StructLoadOnce_plain_");
        assert_statements_are_source(&listing, "main_StructLoadOnce_store_");
    });
}

/// The function that decodes constructor arguments is made by the compiler for
/// the whole constructor, so it is generated entry code. The constructor body
/// is written code.
#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/constructor_arguments", glob: "main.sol")]
fn locations_constructor_argument_copy_is_generated(fixture: Fixture<&str>) {
    with_emission(fixture, FixtureOptions::default(), |db, emitted| {
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        assert_helpers_are_generated(&listing, "main_C_copy_arguments_for_constructor_", "entry");
        assert_statements_are_source(&listing, "main_C_init__");
    });
}

/// The text that a listing line is located at.
fn listing_text<'a>(source: &'a str, line: &str) -> &'a str {
    let (start, end) = listing_range(line);
    &source[start..end]
}

/// One `match` statement of a listed function: its own text, the text of its
/// scrutinee and of the pattern of each alternative, and the statements below
/// it.
struct ListedMatch<'a, 'b> {
    text: &'a str,
    scrutinee: &'a str,
    alternatives: Vec<&'a str>,
    below: Vec<&'b str>,
}

/// Every `match` statement of `function`, outermost first, as listed.
fn listed_matches<'a, 'b>(source: &'a str, function: &[&'b str]) -> Vec<ListedMatch<'a, 'b>> {
    let mut found = Vec::new();
    for (at, line) in function.iter().enumerate() {
        if !line.trim_start().starts_with("S match ") {
            continue;
        }
        let depth = listing_indent(line);
        let below = function[at + 1..]
            .iter()
            .copied()
            .take_while(|next| listing_indent(next) > depth)
            .collect::<Vec<_>>();
        found.push(ListedMatch {
            text: listing_text(source, line),
            scrutinee: listing_text(source, below[0]),
            alternatives: below
                .iter()
                .filter(|next| {
                    listing_indent(next) == depth + 2 && next.trim_start().starts_with("A ")
                })
                .map(|next| listing_text(source, next))
                .collect(),
            below,
        });
    }
    found
}

/// A `match` is located at its scrutinee, each test at the pattern of its
/// alternative, the reads that bind the variables of an arm at the patterns of
/// the arm, each variable at its own text where the bindings are made in the
/// order of the text, and the code of an arm at its own statements. Only the
/// `match` statement itself has the range of the whole `match`.
#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/regressions/locations/match_positions", glob: "main.sol")]
fn locations_match_tests_and_bindings_are_located_at_patterns(fixture: Fixture<&str>) {
    let source = fixture.content().to_string();
    with_emission(fixture, FixtureOptions::default(), move |db, emitted| {
        assert_emission_diagnostics(&emitted, true);
        let listing = solcore_hull::origin_listing(db, &emitted.program);
        let function =
            |name: &str| listing_function(&listing, &format!("main_MatchPositions_{name}_"));
        let matches = |name: &str| {
            let function = function(name);
            listed_matches(&source, &function)
                .into_iter()
                .map(|found| {
                    (
                        if found.text.starts_with("match") {
                            "match".to_owned()
                        } else {
                            found.text.to_owned()
                        },
                        found.scrutinee.to_owned(),
                        found
                            .alternatives
                            .into_iter()
                            .map(str::to_owned)
                            .collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let strings = |items: &[&str]| {
            items
                .iter()
                .map(|item| (*item).to_owned())
                .collect::<Vec<_>>()
        };
        let case = |scrutinee: &str, alternatives: &[&str]| {
            (
                "match".to_owned(),
                scrutinee.to_owned(),
                strings(alternatives),
            )
        };
        // A decision-tree switch inside an arm is a statement of its own, not a
        // source `match`: its text is the pattern that it belongs to.
        let inner = |text: &str, scrutinee: &str, alternatives: &[&str]| {
            (text.to_owned(), scrutinee.to_owned(), strings(alternatives))
        };

        // Two constructors with a payload: each test is at the pattern of its
        // constructor, and the scrutinee at the variable.
        assert_eq!(
            matches("payload"),
            [case("o", &["Opt.None", "Opt.Some(x)"])],
            "{listing}"
        );

        // Arms without a `return`: the same tests, and the arms keep their own
        // statements.
        assert_eq!(
            matches("exits"),
            [case("o", &["Opt.None", "Opt.Some(x)"])],
            "{listing}"
        );

        // Three constructors: the test of each constructor is at its pattern.
        // The test that enters the other two is the failure of the first test
        // and decides for neither of them, so it stays at the first pattern; the
        // tests inside tell the two apart, each at its own pattern.
        assert_eq!(
            matches("three"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["Color.Green", "Color.Blue"]),
            ],
            "{listing}"
        );

        // A wildcard arm serves every constructor that no arm names, so the
        // tests that it serves are at the wildcard.
        assert_eq!(
            matches("wild"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["_", "_"]),
            ],
            "{listing}"
        );

        // Two scrutinees: the decision tree tests the colour first, and the
        // option only where an arm needs it. Each scrutinee is at its own text.
        // `Color.Blue` follows the variable `x` of its arm, which is not bound
        // when the test is made, so the test is at the patterns of the arm.
        assert_eq!(
            matches("pair"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["_", "Opt.Some(x), Color.Blue"]),
                inner("Opt.Some(x), Color.Blue", "o", &["_", "Opt.Some(x)"]),
            ],
            "{listing}"
        );

        // A `match` in an arm is a source `match` of its own, at its own text.
        assert_eq!(
            matches("nested"),
            [
                case("o", &["Opt.None", "Opt.Some(x)"]),
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["_", "_"]),
            ],
            "{listing}"
        );

        // A call is evaluated into a temporary at the scrutinee, which the
        // tests read.
        assert_eq!(
            matches("call"),
            [case("pick(n)", &["Opt.None", "Opt.Some(x)"])],
            "{listing}"
        );
        let call = function("call");
        let temporary = call
            .iter()
            .find(|line| line.trim_start().starts_with("S let $match_scrutinee"))
            .expect("a temporary for the call");
        assert_eq!(listing_text(&source, temporary), "pick(n)", "{listing}");

        // Literals: each test is at its literal, the default at its wildcard.
        assert_eq!(
            matches("word_cases"),
            [case("w", &["0", "7", "_"])],
            "{listing}"
        );

        // The first arm leaves the column that is tested first unconstrained.
        // Each constructor is tested at the arm that names it, not at the `_`
        // of the first arm that serves it too; the test of `o` that the first
        // arm needs is at its pattern.
        assert_eq!(
            matches("lead"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "o", &["_", "Opt.Some(x)"]),
                inner("Color.Red", "Color.Red", &["Color.Green", "Color.Blue"]),
                inner("Color.Green", "o", &["_", "Opt.Some(x)"]),
                inner("Color.Blue", "o", &["_", "Opt.Some(x)"]),
            ],
            "{listing}"
        );
        assert_eq!(
            matches("lead_words"),
            [
                case("w", &["0", "1", "_"]),
                inner("0", "o", &["_", "Opt.Some(x)"]),
                inner("1", "o", &["_", "Opt.Some(x)"]),
                inner("_", "o", &["_", "Opt.Some(x)"]),
            ],
            "{listing}"
        );

        // A trailing wildcard serves the constructors that no arm names, and
        // only those: `Color.Blue` is tested at its own arm.
        assert_eq!(
            matches("trailing"),
            [
                case("c", &["_", "_"]),
                inner("_", "_", &["_", "Color.Blue"]),
            ],
            "{listing}"
        );

        // One constructor: no test, and the two variables have the text of
        // their own.
        assert_eq!(matches("two_vars"), [], "{listing}");

        // A variable arm serves the constructors that no arm names, at the
        // variable.
        assert_eq!(
            matches("whole"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["other", "other"]),
            ],
            "{listing}"
        );

        // Patterns inside patterns. The value of the first field is read for the
        // first test, which is at the arm that serves `Opt.None` with a wildcard;
        // the test of `Opt.None` in the second field is right of the variable
        // `x`, so it is at the patterns of the arm.
        assert_eq!(
            matches("inside"),
            [
                case("_", &["_", "Opt.Some(x)"]),
                inner(
                    "Opt.Some(x)",
                    "Two.Two(Opt.Some(x), Opt.None)",
                    &["Two.Two(Opt.Some(x), Opt.None)", "_"]
                ),
            ],
            "{listing}"
        );

        // An arm after an arm that matches everything is never reached, and no
        // test is at it: the tests that the wildcard serves are at the wildcard,
        // not at `Color.Blue` or at `7`.
        assert_eq!(
            matches("dead"),
            [
                case("c", &["Color.Red", "Color.Red"]),
                inner("Color.Red", "Color.Red", &["_", "_"]),
            ],
            "{listing}"
        );
        assert_eq!(
            matches("dead_words"),
            [case("w", &["0", "_", "_"])],
            "{listing}"
        );

        // One constructor with two variables that the arm uses: no test, the
        // reads of both at the patterns and each variable at its own text.
        assert_eq!(matches("both"), [], "{listing}");

        // The option is tested before the word, so the variables of the first
        // arm are bound in another order than they are written: `y` before `x`,
        // with no location. The reads of the variables in the arm keep the text
        // of the variable, as every read of a variable has the text of its
        // declaration.
        assert_eq!(
            matches("reversed"),
            [case("o", &["x, Opt.None", "x, Opt.Some(y)"])],
            "{listing}"
        );
        let reversed = function("reversed");
        let unplaced = reversed
            .iter()
            .filter(|line| line.trim_start().starts_with("S let ") && line.ends_with(" none"))
            .map(|line| line.trim_start())
            .collect::<Vec<_>>();
        assert_eq!(unplaced, ["S let y none", "S let x none"], "{listing}");
        for (at, line) in reversed.iter().enumerate() {
            if line.trim_start().starts_with("S return ") {
                let below = reversed[at + 1..]
                    .iter()
                    .take_while(|next| listing_indent(next) > listing_indent(line))
                    .filter(|next| next.trim_start().starts_with("E var "))
                    .map(|next| listing_text(&source, next))
                    .collect::<Vec<_>>();
                assert!(
                    !below.is_empty() && below.iter().all(|text| ["x", "y"].contains(text)),
                    "the reads of the variables in `{line}`: {below:?}\n{listing}"
                );
            }
        }

        for name in [
            "payload",
            "exits",
            "three",
            "wild",
            "pair",
            "nested",
            "call",
            "word_cases",
            "lead",
            "lead_words",
            "trailing",
            "two_vars",
            "whole",
            "inside",
            "dead",
            "dead_words",
            "both",
            "reversed",
        ] {
            let function = function(name);
            for found in listed_matches(&source, &function) {
                // Only a source `match` has the text of a whole `match`, and
                // exactly once: no statement below it has its range.
                if found.text.starts_with("match") {
                    let whole = found.text;
                    let repeats = found
                        .below
                        .iter()
                        .filter(|line| {
                            line.trim_start().starts_with("S ")
                                && !line.ends_with(" none")
                                && listing_text(&source, line) == whole
                        })
                        .count();
                    assert_eq!(repeats, 0, "{name}: {whole}\n{listing}");
                }
            }

            // The reads of the pattern variables are at the patterns of their
            // arm, from the first to the last, which start before every
            // variable; each variable is bound at its own text, in the order of
            // the text. The statements of an arm keep their own text.
            let mut last_alternative = None;
            let mut previous: Option<&str> = None;
            for line in &function {
                let line = line.trim_start();
                if line.starts_with("A ") {
                    last_alternative = Some(listing_text(&source, line));
                }
                if line.starts_with("S let $match_bind") {
                    let text = listing_text(&source, line);
                    // The text of the patterns of an arm: what follows `case`,
                    // without the parentheses of several patterns.
                    assert!(
                        source.contains(&format!("case ({text})"))
                            || source.contains(&format!("case {text} {{")),
                        "{name}: {line}\n{listing}"
                    );
                }
                // Variables bound out of the order of the text have no text
                // (`none`), which only `reversed` has.
                let unplaced = line.ends_with(" none");
                assert!(!unplaced || name == "reversed", "{name}: {line}\n{listing}");
                if (line.starts_with("S let x ") || line.starts_with("S let y ")) && !unplaced {
                    let text = listing_text(&source, line);
                    assert_eq!(
                        text,
                        &line["S let ".len()..][..1],
                        "{name}: {line}\n{listing}"
                    );
                }
                if line.starts_with("S let other ") {
                    assert_eq!(
                        listing_text(&source, line),
                        "other",
                        "{name}: {line}\n{listing}"
                    );
                }
                // An assignment right after its declaration has its text.
                if line.starts_with("S assign")
                    && !unplaced
                    && let Some(declaration) = previous.filter(|p| p.starts_with("S let "))
                {
                    assert_eq!(
                        listing_text(&source, line),
                        listing_text(&source, declaration),
                        "{name}: {line}\n{listing}"
                    );
                }
                // The block of an arm has the text of the arm, and the block
                // that holds the last constructor of a switch the pattern of the
                // alternative that it is in.
                if line.starts_with("S block") {
                    assert!(
                        listing_text(&source, line).starts_with("case ")
                            || Some(listing_text(&source, line)) == last_alternative,
                        "{name}: {line}\n{listing}"
                    );
                }
                // The comment that names a constructor is at the pattern of the
                // alternative that holds it.
                if line.starts_with("S comment") {
                    assert_eq!(
                        Some(listing_text(&source, line)),
                        last_alternative,
                        "{name}: {line}\n{listing}"
                    );
                }
                if line.starts_with("S return ") {
                    assert!(
                        listing_text(&source, line).starts_with("return "),
                        "{name}: {line}\n{listing}"
                    );
                }
                previous = Some(line);
            }
        }
    });
}
