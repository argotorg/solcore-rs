# From Solidity to Solcore

## What carries over

The counter below stores `count` between calls. Starting from zero,
calling `add(2)` and then `add(3)` makes `read()` return `5`.

```solidity
pragma solcore;

import * from std;
import * from std.dispatch;

contract Counter {
    count: uint256;

    function add(amount: uint256) public {
        count = count + amount;
    }

    function read() public returns (uint256) {
        return count;
    }
}
```

| Solidity | Solcore |
| --- | --- |
| Source files and imports | Keep the `.sol` extension. Start each file with `pragma solcore;`. Import `uint256` from std. Write module names such as `std.dispatch` without quotes or a file extension. |
| Fields and parameters | Write the name first. Use `owner: address;` for a field and `amount: uint256` for a parameter. |
| Constructors and Ether | `constructor()` runs at deployment. A method that accepts Ether uses `public payable`. Constructors and fallbacks take `payable` without `public`. |
| Control flow | Use `if`, `else`, `for`, `while`, `break`, `continue` and `return`. A loop can start with `for (let i: uint256 = 0; i < xs.length; i += 1)`. |
| Call context | Use `msgSender()` and `msgValue()` from std for `msg.sender` and `msg.value`. |
| Keccak hashing | For Solidity’s `keccak256`, use `keccak256_(data)` on bytes in memory or `keccakLit("abc")` on a string literal at compile time. |
| Mappings | Declare `balances: mapping(address => uint256);`. Read and write `balances[who]`. Mappings can nest. |
| Structs | Write `struct Point { x: uint256; y: uint256; }`. Build a value with `Point(a, b)` and access its fields with `p.x` and `p.y`. |
| Reverting | Use `require(cond, "message")` or `revertWithError("message")` from std. The revert data is the message bytes, without Solidity’s `Error(string)` envelope. For `require(cond)` without a message, write `if (!cond) { revertEmpty(); }`. That revert has no data. |
| Inline assembly | Use `assembly { ... }` for Yul. For example, `let value: word;` can receive the result of `value := callvalue()` inside the block. |

## What differs

| Topic | How to write it in Solcore |
| --- | --- |
| Types and inference | Give each named function parameter a type. Omit `returns` for the unit result `()`. Locals can use inference (`let who = msgSender();`) or an annotation (`let x: word = 0;`). |
| Return values | A `return` must be the last statement in its block. A named function can also return its final expression by leaving off the semicolon. In `read()` above, the body could be `{ count }`. |
| Data and matching | An enum variant can carry a value, as in `enum Option<a> { None, Some(a) }`. In `match (option)`, `case Option.Some(value)` binds the payload. Cover all cases or use `default` for the rest. |
| Type classes and instances | A `trait` declares operations. An `impl` supplies them for a type. `Toggle.toggle(x)` uses `impl Toggle<Switch>` when `x` is a `Switch`. Use `where a: Ord` to require ordering in a generic function. |
| Compile-time evaluation | A `comptime value: uint256` parameter requires an argument known at compile time. A function returning `comptime<uint256>` needs all its arguments at compile time. A local of that type needs an initializer and cannot be reassigned. |
| Storage | Field initializers run in declaration order before the constructor body. Import `std.Generic` and `std.StorageGeneric` to derive storage operations for a struct whose fields support them. |
| Mapping fields | A mapping field cannot have an initializer or be assigned wholesale. `let t = balances;` keeps a handle to the same entries. A struct can contain a mapping, but storing that struct can require explicit `StorageSize`, `CanStore` and `CanWrite` implementations. |
| Dynamic arrays | A field `xs: uint256[];` lives in storage and supports `xs.push(v)`. A plain `uint256[]` local, parameter or result lives in memory. Use `calldata<uint256[]>` for a calldata view. |
| Allocation | `new uint256[](n)` allocates a memory array. The length `n` has type `uint256` and the array cannot grow. Use `xs.length` and `xs[i]`. |
| Strings and bytes | Declare fields as `name: string;` and `content: bytes;`. Reading either loads it into memory. Use `memory<string>` and `memory<bytes>` in public signatures. Fixed byte types include `bytes4` and `bytes32`. |
| Visibility | With generated dispatch, `public` exposes a contract function. Omit it for a helper. Write a getter explicitly, as in `read()`. Use `export` to control which names other modules can import. |
| Runtime entry | A contract function named `main()` supplies the runtime itself. It cannot take arguments or coexist with another public method or a fallback. |
| ABI | `std.dispatch` routes calls by four-byte selector. `returns (uint256, bool)` gives two outputs. `returns ((uint256, bool))` gives one tuple. A user-defined data type with one constructor maps to a tuple of its fields. Multi-variant types can use Solcore’s `sum(...)` signature. |
| Rejected calls | std reverts with a four-byte error where Solidity reverts without data: `NonPayableReceivedValue()` for value sent to a method without `payable`, `ABIInputTruncated()` for calldata shorter than the arguments, and `NoSelectorMatchedWithoutFallback()` for an unknown selector in a contract without `fallback()`. An argument whose word does not fit its type is rejected the same way: `DirtyHigherBitsForAddress()` for an `address` above 160 bits, `DirtyHigherBitsForInteger()` for a `uintN` or `intN` below 256 bits, `DirtyHigherBitsForBool()` for a `bool` that is neither 0 nor 1, and `DirtyPaddingForBytes4()` for a `bytes4` with bytes after the four. Reading an `address` or narrow integer field whose stored word does not fit reverts with the argument's error too. A `bool` field reads as `true` for every nonzero word. |
| Nested tuples | The ABI flattens `(A, (B, C))` to `(A, B, C)`. Use `(A, TupleValue<(B, C)>)` to preserve the inner tuple. |
| Interfaces and external calls | Import `std.external`. `interface IToken { function transfer(to: address, amount: uint256) returns (bool); }` declares another contract’s functions, and `IToken(addr).transfer(to, amount)` calls one. The call sends no value. If it fails, the caller reverts with the same data. `contract C satisfies IToken` checks the public functions of `C` against the interface. |
| Integer widths | std provides `uint256`. Use `import * from std.unsigned;` for `uint8`, `uint16`, `uint32`, `uint64` and `uint128`. `std.signed` provides signed integers at those widths plus `int256`. |
| Checked arithmetic | Unconstrained integer arithmetic defaults to std’s `uint256`. For the integer types above, overflow and underflow revert with `Panic(0x11)`. Division or remainder by zero reverts with `Panic(0x12)`. |
| Wrapping arithmetic | Low-level `word` addition and subtraction wrap modulo 2²⁵⁶. For `unchecked { ... }`, use `import * from std.unchecked.unsigned;` or `import * from std.unchecked.signed;`. Called functions keep their own checks. Division by zero still panics. |

## Solidity forms the Rust compiler does not accept

| Solidity form | What you can do in Solcore |
| --- | --- |
| Inheritance and user-defined modifiers | There is no `contract C is Base` or `modifier` declaration. Put shared logic in functions and call guards explicitly. |
| Function and field qualifiers | The signature grammar has no `external`, `internal`, `private`, `view` or `pure`. Fields have no `public` qualifier. |
| `try` / `catch` | Call with std’s `raw_call(target, value, payload)` and supply the encoded payload yourself. Match the pair it returns. It contains a success flag and the return or revert bytes. |
| Events and `emit` | There is no `event` declaration or `emit Transfer(...)` statement. To log a transfer, store the amount in memory and call `log3` from `std.opcodes` with the event signature topic and two indexed addresses. |
| Custom errors | There is no `error CapExceeded();` declaration. Use `require(next <= cap, Error(0xa4875a49));` to revert with just the four-byte selector of `CapExceeded()`. |
| Constants and immutables | There is no file-level `constant` declaration. Fields take neither `constant` nor `immutable`. Use `comptime` for a known calculation. A field set by the constructor remains writable. |
| Contract creation | `new C(...)` cannot deploy a contract. The allocation syntax accepts arrays only. |
| Libraries | There is no `library` declaration. Export functions from a module and import them by name, as in `import { checkedDiv } from option;`. |
| `receive()` and fallback parameters | Use `fallback()` for calldata shorter than four bytes or an unknown selector. It takes no arguments and returns no value. Use `fallback() payable` to accept Ether. |
| Fixed-size arrays | The parser rejects `T[k]`. Use `T[]` and choose the length at allocation. |

Look up compiler messages by code in the [diagnostics index](diagnostics.md).
