use super::*;

fn source(decls: &str, body: &str) -> String {
    format!(
        r#"
pragma solcore;
import * from std;
{decls}
contract C {{
    function main(input: word) returns (word) {{
        {body}
    }}
}}
"#
    )
}

const ADD_N: &str = "function addN(comptime n: word, v: word) returns (word) { return n + v; }";

fn clones_of(output: &SpecializeOutput<'_>, function: &str) -> Vec<String> {
    function_names(output)
        .into_iter()
        .filter(|name| name.contains(function) && name.contains("$v"))
        .collect()
}

#[test]
fn equal_comptime_values_share_one_clone_named_per_callee() {
    let output = specialize_src_with_std(&source(
        ADD_N,
        "return addN(2, input) + addN(2, input) + addN(3, input);",
    ));
    assert_eq!(output.diagnostics, Vec::new());
    let clones = clones_of(&output, "addN");
    assert_eq!(clones.len(), 2, "{clones:?}");
    assert!(
        clones[0].ends_with("$v0") && clones[1].ends_with("$v1"),
        "{clones:?}"
    );
}

#[test]
fn clone_names_do_not_depend_on_other_clones() {
    let alone = specialize_src_with_std(&source(ADD_N, "return addN(2, input);"));
    let with_others = specialize_src_with_std(&source(
        &format!(
            "{ADD_N}\nfunction twice(comptime s: string, v: word) returns (word) {{ return strlenLit(s) + v; }}"
        ),
        "return twice(\"ab\", input) + addN(2, input);",
    ));
    assert_eq!(alone.diagnostics, Vec::new());
    assert_eq!(with_others.diagnostics, Vec::new());
    assert_eq!(clones_of(&alone, "addN"), clones_of(&with_others, "addN"));
}

#[test]
fn struct_and_integer_values_identify_clones() {
    let output = specialize_src_with_std(&source(
        "struct P { x: word; y: word; }
function f(comptime p: P, v: word) returns (word) { return p.x + p.y + v; }
function g(n: integer, v: word) returns (word) { return wordFromInteger(n) + v; }",
        "return f(P(1, 2), input) + f(P(1, 2), input) + f(P(2, 1), input) + g(3, input);",
    ));
    assert_eq!(output.diagnostics, Vec::new());
    assert_eq!(clones_of(&output, "_f_").len(), 2);
    assert_eq!(clones_of(&output, "_g_").len(), 1);
}

#[test]
fn recursion_on_a_growing_comptime_argument_stops_at_the_clone_fuel() {
    let output = specialize_src_with_std_options(
        &source(
            "function f(comptime n: word, v: word) returns (word) {
    if (v == 0) { return n; }
    return f(n + 1, v - 1);
}",
            "return f(0, input);",
        ),
        SpecializeOptions {
            eval_fuel: 64,
            ..SpecializeOptions::default()
        },
    );
    assert!(
        output.diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.kind,
            SpecializeDiagnosticKind::ComptimeFuelExhausted { limit: 64, .. }
        )),
        "{:?}",
        output.diagnostics
    );
}

#[test]
fn a_call_whose_every_parameter_is_comptime_must_still_reduce() {
    let output = specialize_src_with_std(&source(
        "function sumTo(comptime n: word) returns (word) {
    let s: word = 0;
    for (let i: word = 0; i < n; i = i + 1) { s = s + i; }
    return s;
}",
        "return sumTo(4) + input;",
    ));
    assert!(
        output.diagnostics.iter().any(|diagnostic| matches!(
            diagnostic.kind,
            SpecializeDiagnosticKind::ComptimeCallNotEvaluated { .. }
        )),
        "{:?}",
        output.diagnostics
    );
    assert!(clones_of(&output, "sumTo").is_empty());
}
