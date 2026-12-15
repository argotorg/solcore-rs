//! The type checker's static mirror of evaluability (`hir_ty`'s `infer::comptime`)
//! against the evaluator. Each probe calls a function `f` with a known
//! argument at a `comptime` position; the checker's verdict and the
//! evaluator's are pinned side by side, so a form either side gains or loses
//! fails here until the other is brought along (or the difference is pinned
//! on purpose: the forms the checker reads optimistically).

use super::*;

/// Whether the checker accepts the program: no `SC0241` at the `comptime`
/// binding; any other diagnostic is returned as an error.
fn checker_accepts(src: &str) -> Result<bool, Vec<String>> {
    let (db, _, _) = specialize_src_with_std_and_db(src);
    let main_root = PathBuf::from("/main");
    let key = module_key_for_path(LibraryId::Main, &main_root, &main_root.join("main.sol"))
        .expect("file under main root");
    let module = module_id_from_key(db, &key);
    let diagnostics = hir_ty::infer::check_module_types(db, module);
    let codes = diagnostics
        .iter()
        .filter_map(|diagnostic| match diagnostic {
            hir::diag::AnyDiagnostic::Typeck(diagnostic) => diagnostic.code.clone(),
            other => Some(format!("{other:?}")),
        })
        .collect::<Vec<_>>();
    match codes.as_slice() {
        [] => Ok(true),
        [code] if code == "SC0241" => Ok(false),
        _ => Err(codes),
    }
}

/// Whether the evaluator reduces the call: no specializer diagnostic.
fn evaluator_reduces(src: &str) -> bool {
    specialize_src_with_std(src).diagnostics.is_empty()
}

fn probe(top: &str, members: &str) -> String {
    format!(
        r#"
pragma solcore;
import * from std;
{top}
contract C {{
    total: word;
    {members}
    function main() returns (word) {{
        let c: comptime<word> = f(1);
        return c;
    }}
}}
"#
    )
}

struct Probe {
    name: &'static str,
    top: &'static str,
    members: &'static str,
    /// The checker's verdict, then the evaluator's.
    verdicts: (bool, bool),
}

const PROBES: &[Probe] = &[
    Probe {
        name: "arithmetic",
        top: "function f(x: word) returns (word) { return x * 2 + 1; }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "if",
        top: "function f(x: word) returns (word) { if (x > 0) { return x; } return 2; }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "match",
        top: "function f(x: word) returns (word) {
    match (x > 0) {
        case (true) { return 1; }
        case (false) { return 2; }
    }
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "while loop",
        top: "function f(x: word) returns (word) {
    let r: word = 0;
    while (r < x) { r = r + 1; }
    return r;
}",
        members: "",
        verdicts: (false, false),
    },
    // The form the checker refuses that the evaluator reduces: a loop in a branch
    // that is not taken (the audit fixture
    // `known_if_binding_order/skipped_loop_restore`).
    Probe {
        name: "loop in a branch not taken",
        top: "function f(x: word) returns (word) {
    if (x > 5) {
        let r: word = x;
        while (r > 0) { r = r - 1; }
        return r;
    }
    return x;
}",
        members: "",
        verdicts: (false, true),
    },
    Probe {
        name: "storage read",
        top: "",
        members: "function f(x: word) returns (word) { return total + x; }",
        verdicts: (false, false),
    },
    Probe {
        name: "storage write",
        top: "",
        members: "function f(x: word) returns (word) { total = x; return x; }",
        verdicts: (false, false),
    },
    Probe {
        name: "interpreted assembly",
        top: "function f(x: word) returns (word) {
    let r: word = 0;
    assembly { r := add(x, shl(1, 3)) }
    return r;
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "environment assembly",
        top: "function f(x: word) returns (word) {
    let r: word = 0;
    assembly { r := caller() }
    return r + x;
}",
        members: "",
        verdicts: (false, false),
    },
    Probe {
        name: "memory assembly",
        top: "function f(x: word) returns (word) {
    let r: word = 0;
    assembly {
        mstore(0, x)
        r := mload(0)
    }
    return r;
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "evaluable helper",
        top: "function g(x: word) returns (word) { return x + 1; }
function f(x: word) returns (word) { return g(x) + g(2); }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "loop in a helper",
        top: "function g(x: word) returns (word) {
    let r: word = 0;
    while (r < x) { r = r + 1; }
    return r;
}
function f(x: word) returns (word) { return g(x); }",
        members: "",
        verdicts: (false, false),
    },
    Probe {
        name: "self recursion",
        top: "function f(x: word) returns (word) { if (x == 0) { return 7; } return f(x - 1); }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "mutual recursion",
        top: "function g(x: word) returns (word) { if (x == 0) { return 7; } return f(x - 1); }
function f(x: word) returns (word) { if (x == 0) { return 7; } return g(x - 1); }",
        members: "",
        verdicts: (false, false),
    },
    Probe {
        name: "panic guard statement",
        top: "function f(x: word) returns (word) { if (x > 10) { panic(0x01); } return x; }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "builtins",
        top: "function f(comptime x: word) returns (word) {
    return wordFromInteger(integerAdd(wordToInteger(x), 2));
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "std intrinsics",
        top: "function f(x: word) returns (word) { return addWord(addWord(x, 3), 1); }",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "trait method",
        top: "function f(x: word) returns (word) { return Typedef.rep(uint256(x)); }",
        members: "",
        verdicts: (true, true),
    },
    // Closure calls are read optimistically by the checker. The evaluator
    // reduces the direct call of a `let`-bound lambda never assigned again
    // (package B) and a closure passed to another function (its clones), not
    // yet a closure read back from a struct.
    Probe {
        name: "closure call",
        top: "function f(x: word) returns (word) {
    let g = lam (y: word) -> word { return y + 1; };
    return g(x);
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "closure passed to a function",
        top: "function apply(h: (word) -> word, y: word) returns (word) { return h(y); }
function f(x: word) returns (word) {
    let g = lam (y: word) -> word { return y + 1; };
    return apply(g, x);
}",
        members: "",
        verdicts: (true, true),
    },
    Probe {
        name: "closure read from a struct",
        top: "struct H { h: function (word) returns (word); }
function f(x: word) returns (word) {
    let s: H = H(lam (y: word) -> word { return y + 1; });
    let k: function (word) returns (word) = s.h;
    return k(x);
}",
        members: "",
        verdicts: (true, false),
    },
];

#[test]
fn the_checkers_evaluability_is_pinned_against_the_evaluators() {
    let mut mismatches = Vec::new();
    for probe_case in PROBES {
        let src = probe(probe_case.top, probe_case.members);
        let checker = match checker_accepts(&src) {
            Ok(accepts) => accepts,
            Err(codes) => {
                mismatches.push(format!(
                    "{}: checker diagnostics {codes:?}",
                    probe_case.name
                ));
                continue;
            }
        };
        let verdicts = (checker, evaluator_reduces(&src));
        if verdicts != probe_case.verdicts {
            mismatches.push(format!(
                "{}: pinned {:?}, got {:?}",
                probe_case.name, probe_case.verdicts, verdicts
            ));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
