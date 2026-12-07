// Thin CLI over solcore-rs's own comment parser and ABI encoder.
use std::{env, io::{self, Read}, str::SplitWhitespace};
use directives::{AbiShape, ResolvedE2eAction, ResolvedExpectedOutcome};

fn shapes(items: &mut SplitWhitespace<'_>, count: usize) -> Vec<AbiShape> {
    (0..count).map(|_| match items.next().expect("missing ABI shape") {
        "word" => AbiShape::Word, "bool" => AbiShape::Bool, "address" => AbiShape::Address,
        "bytes32" => AbiShape::Bytes32, "unit" => AbiShape::Unit,
        tuple if tuple.starts_with("tuple:") => AbiShape::Tuple(shapes(items, tuple[6..].parse().unwrap())),
        name => AbiShape::Unsupported(name.to_owned()),
    }).collect()
}

fn params(text: &str) -> Vec<AbiShape> {
    let mut items = text.split_whitespace();
    let count = items.next().unwrap().parse().unwrap();
    let result = shapes(&mut items, count);
    assert!(items.next().is_none());
    result
}

fn hex(bytes: &[u8]) -> String {
    let mut value = String::from("0x");
    for byte in bytes { use std::fmt::Write; write!(value, "{byte:02x}").unwrap(); }
    value
}

fn expectation(action: &ResolvedExpectedOutcome) -> String {
    match action {
        ResolvedExpectedOutcome::Return(data) => format!("success {}", hex(data)),
        ResolvedExpectedOutcome::Revert(data) => format!("revert {}", data.as_deref().map(hex).unwrap_or("*".into())),
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let comments = text.split('\0');
    if args[0] == "scenario" {
        let v = directives::parse_e2e_scenario(&args[1], comments).unwrap().unwrap();
        let c = &v.constructor;
        println!("deploy {} {} {} {}", hex(&c.calldata), c.value_rpc_quantity(),
            if c.expected_success {"success"} else {"revert"}, c.expected_output.as_deref().map(hex).unwrap_or("*".into()));
        for call in v.calls {
            println!("raw {} {} {} {}", call.calldata, call.value_rpc_quantity(),
                expectation(&call.expected), hex(call.label.as_bytes()));
        }
    } else {
        let selector = u32::from_str_radix(args[2].trim_start_matches("0x"), 16).unwrap().to_be_bytes();
        for call in directives::resolve_e2e_comments(&args[1], selector, &params(&args[3]), &params(&args[4]), comments).unwrap() {
            match call.action {
                ResolvedE2eAction::Call(result) => println!("call {} 0x0 {}", call.calldata, expectation(&result)),
                ResolvedE2eAction::Send => println!("send {} 0x0 success *", call.calldata),
            }
        }
    }
}
