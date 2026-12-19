use super::{BigInt, IntegerType, integer_types, word};
use crate::e2e::encode_hex;
use hir::keccak::keccak256;
use std::fmt::Write as _;

pub(super) fn fixtures() -> Vec<(String, String)> {
    let mut fixtures: Vec<_> = integer_types()
        .into_iter()
        .map(|(name, ty)| {
            let source = source(&name, &ty);
            (name, source)
        })
        .collect();
    fixtures.push((
        "address".into(),
        word_conversion_source("address", 160, 0, "DirtyHigherBitsForAddress()"),
    ));
    fixtures.push((
        "bytes4".into(),
        word_conversion_source("bytes4", 32, 224, "DirtyPaddingForBytes4()"),
    ));
    fixtures
}

fn source(name: &str, ty: &IntegerType) -> String {
    let mut source = String::from(
        "pragma solcore;\nimport * from std;\nimport * from std.signed;\nimport * from std.unsigned;\n\
         import * from std.dispatch;\nimport * from std.Generic;\nimport * from std.ABIGeneric;\n\
         import { mstore, sstore } from std.opcodes;\n\
         // #[scenario(\"integer_abi\")]\n// #[deploy(0x) -> success]\n",
    );
    let echo = format!("echo({name})");
    let pair = format!("pair({name},{name})");
    let array = format!("arrayLast({name}[])");
    let conversions = [
        "encodeRaw(uint256)",
        "construct(uint256)",
        "indirect(uint256)",
        "genericAbs(uint256)",
        "fromWord(uint256)",
        "loadSlot(uint256)",
        "loadMemory(uint256)",
    ];
    let mut values = vec![BigInt::from(0), BigInt::from(1), ty.max.clone()];
    if ty.signed {
        values.extend([ty.min.clone(), BigInt::from(-1)]);
    }
    for value in &values {
        let args = std::slice::from_ref(value);
        for method in [echo.as_str(), "memoryDecode(uint256)"]
            .into_iter()
            .chain(conversions)
        {
            case(
                &mut source,
                method,
                args,
                &success(args),
                "canonical scalar",
            );
        }
    }
    let bounds = [ty.min.clone(), ty.max.clone()];
    for method in [pair.as_str(), "memoryPair(uint256,uint256)"] {
        case(
            &mut source,
            method,
            &bounds,
            &success(&bounds),
            "tuple boundaries",
        );
    }
    let elements = [ty.max.clone(), ty.min.clone()];
    let expected = success(std::slice::from_ref(&ty.min));
    case(
        &mut source,
        &array,
        &array_args(&elements),
        &expected,
        "calldata array boundaries",
    );
    case(
        &mut source,
        "memoryArray(uint256,uint256)",
        &elements,
        &expected,
        "memory array boundaries",
    );

    let truncated = revert("ABIInputTruncated()");
    let mut short_call = calldata(&echo, &[0.into()]);
    short_call.truncate(short_call.len() - 2);
    raw_case(
        &mut source,
        &short_call,
        &truncated,
        "31-byte scalar calldata",
    );
    case(
        &mut source,
        "memoryTruncated(uint256)",
        &[0.into()],
        &truncated,
        "31-byte scalar memory",
    );
    case(
        &mut source,
        &array,
        &[32.into(), 2.into(), 0.into()],
        &truncated,
        "missing second array element",
    );

    let dirty_padding = revert("DirtyHigherBitsForInteger()");
    for raw in dirty_values(ty) {
        let raw_arg = std::slice::from_ref(&raw);
        for method in [echo.as_str(), "memoryDecode(uint256)"] {
            case(
                &mut source,
                method,
                raw_arg,
                &dirty_padding,
                "reject dirty scalar padding",
            );
        }
        let elements = [0.into(), raw.clone()];
        for method in [
            pair.as_str(),
            "memoryPair(uint256,uint256)",
            "memoryArray(uint256,uint256)",
        ] {
            case(
                &mut source,
                method,
                &elements,
                &dirty_padding,
                "reject dirty nested padding",
            );
        }
        case(
            &mut source,
            &array,
            &array_args(&elements),
            &dirty_padding,
            "reject dirty calldata array padding",
        );
        for method in conversions {
            case(
                &mut source,
                method,
                raw_arg,
                &dirty_padding,
                "reject noncanonical construction",
            );
        }
    }
    write!(source, r#"contract IntegerAbi {{
    function echo(x: {name}) public returns ({name}) {{ return x; }}
    function memoryDecode(raw: uint256) public returns ({name}) {{
        return abi_decode(abi_encode(raw), @{name}, @MemoryWordReader);
    }}
    function encodeRaw(raw: uint256) public returns ({name}) {{
        return Typedef.abs(Typedef.rep(raw));
    }}
    function construct(raw: uint256) public returns (uint256) {{
        return uint256(Typedef.rep({name}(Typedef.rep(raw))));
    }}
    function indirect(raw: uint256) public returns (uint256) {{
        let conversion: function(word) returns ({name}) = {name};
        return uint256(Typedef.rep(apply(conversion, Typedef.rep(raw))));
    }}
    function genericAbs(raw: uint256) public returns (uint256) {{
        let value: {name} = abstractWord(Typedef.rep(raw));
        return uint256(Typedef.rep(value));
    }}
    function fromWord(raw: uint256) public returns (uint256) {{
        let value: {name} = Num.fromWord(Typedef.rep(raw));
        return uint256(Typedef.rep(value));
    }}
    function loadSlot(raw: uint256) public returns (uint256) {{
        sstore(0, Typedef.rep(raw));
        let value: {name} = StorageType.load(0);
        return uint256(Typedef.rep(value));
    }}
    function loadMemory(raw: uint256) public returns (uint256) {{
        let a: memory<DynArray<{name}>> = new {name}[](1);
        mstore(Typedef.rep(a) + 32, Typedef.rep(raw));
        return uint256(Typedef.rep(a[uint256(0)]));
    }}
    function pair(a: {name}, b: {name}) public returns ({name}, {name}) {{ return (a, b); }}
    function memoryPair(a: uint256, b: uint256) public returns ({name}, {name}) {{
        return abi_decode(abi_encode((a, b)), @({name}, {name}), @MemoryWordReader);
    }}
    function arrayLast(values: calldata<array<{name}>>) public returns ({name}) {{
        return values[uint256(1)];
    }}
    function memoryArray(a: uint256, b: uint256) public returns ({name}) {{
        let raw: memory<DynArray<uint256>> = [a, b];
        let values: memory<DynArray<{name}>> = abi_decode(abi_encode(raw), @memory<DynArray<{name}>>, @MemoryWordReader);
        return values[uint256(1)];
    }}
    function memoryTruncated(raw: uint256) public returns ({name}) {{
        let encoded = abi_encode(raw);
        mstore(Typedef.rep(encoded), 31);
        return abi_decode(encoded, @{name}, @MemoryWordReader);
    }}
}}

function apply<t>(f: function(word) returns (t), w: word) returns (t) {{ return f(w); }}
function abstractWord<t>(w: word) returns (t) where t: Typedef<word> {{ return Typedef.abs(w); }}
"#).unwrap();
    source
}

fn dirty_values(ty: &IntegerType) -> Vec<BigInt> {
    if ty.bits == 256 {
        return Vec::new();
    }
    let modulus = BigInt::from(1) << ty.bits;
    let mut values = vec![&modulus + 1];
    if ty.signed {
        values.extend([
            &modulus - 1, // Missing sign extension of -1.
            -&ty.min,     // Missing sign extension of the minimum.
            &ty.min - 1,  // Ones above a positive sign bit.
        ]);
    } else {
        values.extend([modulus, BigInt::from(-1)]);
    }
    values
}

fn word_conversion_source(name: &str, bits: usize, abi_shift: usize, error: &str) -> String {
    let address_storage = name == "address";
    let (opcodes, loads): (&str, &[&str]) = if address_storage {
        ("mstore, sload, sstore", &["loadSlot", "loadMemory"])
    } else {
        ("mstore", &["loadMemory"])
    };
    let mut source = format!(
        "pragma solcore;\nimport * from std;\nimport * from std.dispatch;\n\
         import {{ {opcodes} }} from std.opcodes;\n\
         // #[scenario(\"word_conversion\")]\n// #[deploy(0x) -> success]\n",
    );
    let limit = BigInt::from(1) << bits;
    let max = &limit - 1;
    let dirty = revert(error);
    let echo = format!("echo({name})");
    for value in [
        0.into(),
        1.into(),
        &max - 1,
        max,
        limit.clone(),
        &limit + 1,
        BigInt::from(1) << 200,
        (BigInt::from(1) << 256) - 1,
    ] {
        let args = std::slice::from_ref(&value);
        let outcome = if value < limit {
            success(args)
        } else {
            dirty.clone()
        };
        for method in ["direct", "indirect", "abs", "genericAbs"]
            .iter()
            .chain(loads)
        {
            case(
                &mut source,
                &format!("{method}(uint256)"),
                args,
                &outcome,
                "internal word",
            );
        }
        if value < limit || abi_shift == 0 {
            let wire = &value << abi_shift;
            let args = std::slice::from_ref(&wire);
            let outcome = if value < limit {
                success(args)
            } else {
                dirty.clone()
            };
            for method in [echo.as_str(), "memoryDecode(uint256)"] {
                case(&mut source, method, args, &outcome, "ABI word");
            }
            if address_storage && value < limit {
                case(
                    &mut source,
                    "storeSlot(address)",
                    args,
                    &success(std::slice::from_ref(&value)),
                    "typed store writes the internal word",
                );
            }
        }
    }
    if abi_shift != 0 {
        for wire in [
            BigInt::from(1),
            (BigInt::from(0x12345678u32) << abi_shift) + 1,
            (BigInt::from(1) << abi_shift) - 1,
        ] {
            for method in [echo.as_str(), "memoryDecode(uint256)"] {
                case(
                    &mut source,
                    method,
                    std::slice::from_ref(&wire),
                    &dirty,
                    "dirty ABI padding",
                );
            }
        }
    }
    source.push_str("contract WordConversion {\n");
    if address_storage {
        source.push_str("    stored: address;\n");
    }
    write!(
        source,
        r#"    function direct(raw: uint256) public returns (uint256) {{
        return uint256(Typedef.rep({name}(Typedef.rep(raw))));
    }}
    function indirect(raw: uint256) public returns (uint256) {{
        return uint256(Typedef.rep(apply({name}, Typedef.rep(raw))));
    }}
    function abs(raw: uint256) public returns (uint256) {{
        let value: {name} = Typedef.abs(Typedef.rep(raw));
        return uint256(Typedef.rep(value));
    }}
    function genericAbs(raw: uint256) public returns (uint256) {{
        let value: {name} = abstractWord(Typedef.rep(raw));
        return uint256(Typedef.rep(value));
    }}
"#
    )
    .unwrap();
    if address_storage {
        source.push_str(
            r#"    function loadSlot(raw: uint256) public returns (uint256) {
        sstore(0, Typedef.rep(raw));
        return uint256(Typedef.rep(stored));
    }
    function storeSlot(value: address) public returns (uint256) {
        stored = value;
        return uint256(sload(0));
    }
"#,
        );
    }
    write!(
        source,
        r#"    function loadMemory(raw: uint256) public returns (uint256) {{
        let values: memory<DynArray<{name}>> = new {name}[](1);
        mstore(Typedef.rep(values) + 32, Typedef.rep(raw));
        return uint256(Typedef.rep(values[uint256(0)]));
    }}
    function echo(value: {name}) public returns ({name}) {{ return value; }}
    function memoryDecode(raw: uint256) public returns ({name}) {{
        return abi_decode(abi_encode(raw), @{name}, @MemoryWordReader);
    }}
}}
function apply<t>(f: function(word) returns (t), w: word) returns (t) {{ return f(w); }}
function abstractWord<t>(w: word) returns (t) where t: Typedef<word> {{ return Typedef.abs(w); }}
"#
    )
    .unwrap();
    source
}

fn selector(signature: &str) -> String {
    encode_hex(&keccak256(signature.as_bytes())[..4])
}

fn words(values: &[BigInt]) -> String {
    values
        .iter()
        .map(|value| format!("{:0>64}", word(value).to_str_radix(16)))
        .collect()
}

fn calldata(signature: &str, args: &[BigInt]) -> String {
    format!("{}{}", selector(signature), words(args))
}

fn array_args(elements: &[BigInt]) -> Vec<BigInt> {
    let mut args = vec![32.into(), elements.len().into()];
    args.extend_from_slice(elements);
    args
}

fn success(values: &[BigInt]) -> String {
    format!("success(0x{})", words(values))
}

fn revert(error: &str) -> String {
    format!("revert(0x{})", selector(error))
}

fn case(source: &mut String, signature: &str, args: &[BigInt], outcome: &str, label: &str) {
    raw_case(
        source,
        &calldata(signature, args),
        outcome,
        &format!("{signature}: {label}"),
    );
}

fn raw_case(source: &mut String, calldata: &str, outcome: &str, label: &str) {
    writeln!(
        source,
        "// #[raw(0x{calldata}, label = \"{label}\") -> {outcome}]"
    )
    .unwrap();
}
