//! The call of a closure whose lambda is known while compiling, such as a
//! `let` bound to a lambda and never assigned again, is reduced while
//! compiling; a closure the evaluator does not follow is refused late.

use super::*;

fn source(decls: &str, body: &str) -> String {
    format!(
        r#"
pragma solcore;
import * from std;
function takeStatic(comptime s: word) returns (word) {{ return s; }}
{decls}
contract C {{
    function main(input: word) returns (word) {{
        {body}
    }}
}}
"#
    )
}

fn assert_reduces(decls: &str, body: &str) {
    let output = specialize_src_with_std(&source(decls, body));
    assert_eq!(output.diagnostics, Vec::new());
}

fn assert_refused_late(decls: &str, body: &str) {
    let output = specialize_src_with_std(&source(decls, body));
    assert!(
        !output.diagnostics.is_empty()
            && output.diagnostics.iter().all(|diagnostic| matches!(
                diagnostic.kind,
                SpecializeDiagnosticKind::ComptimeEvaluationFailed { .. }
                    | SpecializeDiagnosticKind::ComptimeCallNotEvaluated { .. }
                    | SpecializeDiagnosticKind::IntegerErasure { .. }
            )),
        "{:?}",
        output.diagnostics
    );
}

#[test]
fn a_lambda_capturing_a_comptime_parameter_reduces() {
    assert_reduces(
        "function helper(comptime p: word) returns (word) {
    let g: function () returns (word) = lam () -> word { return p; };
    return g();
}
function staticUse(comptime p: word) returns (word) {
    let g: function () returns (word) = lam () -> word { return takeStatic(p); };
    return g();
}",
        "return helper(3) + staticUse(4) + input;",
    );
}

#[test]
fn a_comptime_result_with_a_known_lambda_reduces() {
    assert_reduces(
        "function captured() returns (comptime<word>) {
    let p: comptime<word> = 1;
    let g: function () returns (word) = lam () -> word { return p; };
    return g();
}
function uncaptured() returns (comptime<word>) {
    let g: function (word) returns (word) = lam (y: word) -> word { return y + 1; };
    return g(1);
}",
        "let a: word = captured();
        let b: word = uncaptured();
        return a + b + input;",
    );
}

#[test]
fn a_lambda_called_into_a_comptime_let_reduces() {
    assert_reduces(
        "",
        "let g: function (word) returns (word) = lam (y: word) -> word { return y * 2; };
        let c: comptime<word> = g(3);
        return takeStatic(c) + input;",
    );
}

/// A template (a function with `comptime` parameters evaluated without their
/// values) is refused only if it survives: here every call is specialized.
#[test]
fn a_template_refusal_counts_only_if_the_template_survives() {
    assert_reduces(
        "function helper(comptime p: word, v: word) returns (word) {
    let g: function () returns (word) = lam () -> word { return p; };
    return g() + v;
}
function both(comptime n: word, v: word) returns (word) {
    let g: function () returns (word) = lam () -> word { return n + v; };
    return g();
}",
        "return helper(3, input) + both(2, input);",
    );
}

#[test]
fn closures_the_evaluator_does_not_follow_stay_refused_late() {
    // Read back from a struct.
    assert_refused_late(
        "struct H { f: function (word) returns (word); }
function helper() returns (comptime<word>) {
    let h: H = H(lam (y: word) -> word { return y + 1; });
    let k: function (word) returns (word) = h.f;
    return k(2);
}",
        "let r: word = helper();
        return r + input;",
    );
    // Passed to a function's `comptime` parameter.
    assert_refused_late(
        "function apply(comptime f: function (word) returns (word), comptime y: word) returns (comptime<word>) {
    return f(y);
}
function helper() returns (comptime<word>) {
    return apply(lam (y: word) -> word { return y + 1; }, 2);
}",
        "let r: word = helper();
        return r + input;",
    );
    // Reassigned under a branch.
    assert_refused_late(
        "function helper(comptime p: word) returns (comptime<word>) {
    let g: function (word) returns (word) = lam (y: word) -> word { return y + 1; };
    if (p > 1) {
        g = lam (y: word) -> word { return y + 2; };
    }
    return g(p);
}",
        "let r: word = helper(3);
        return r + input;",
    );
}
