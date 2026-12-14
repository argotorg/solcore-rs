pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

type U = ();
enum Row {
    Row(uint256, U)
}
enum G {
    G(uint256, (), bool)
}
enum One {
    One(())
}
enum E {
    A,
    B(uint256)
}
enum F {
    P(()),
    Q(uint256)
}
enum Envelope {
    Hit(One),
    Other(uint256)
}
enum Box<t> {
    Box(t)
}
enum Outer {
    Outer(One, (uint256, U))
}
enum O {}
impl SigString<O> {
    function sigStr(p: Proxy<O>) returns (string) {
        return "o";
    }
}
type D = Method<O, NonPayable, One, One, function (One) returns (One)>;
function selectorFor<t>(p: Proxy<t>) returns (word) where t: Selector {
    return Typedef.rep(Selector.compute(p));
}

function scalarSelector<n>(p: Proxy<n>) returns (word) where n: SigString {
    return selectorFor(@Method<n, NonPayable, uint256, (), function (uint256) returns (())>);
}

function methodSelector<n, a>(p: Proxy<n>, q: Proxy<a>) returns (word)
where n: SigString, a: MethodFields {
    return selectorFor(@Method<n, NonPayable, a, (), function (a) returns (())>);
}

// Selectors and variant tags use Keccak of the literal preimages below.
// #[deploy(0x) -> success]
// #[raw(0xd1617c7f0000000000000000000000000000000000000000000000000000000000000007, label = "r((uint256,()))") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
// #[raw(0xb559cfdf00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000001, label = "g((uint256,(),bool))") -> success(0x00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xf6666a62, label = "o((()))") -> success(0x)]
// #[raw(0x91db41e8f446c1d0ceceeffa77e664bc78fba57853bda372d626a510062480375fa80e900000000000000000000000000000000000000000000000000000000000000000, label = "e(sum(,uint256))") -> success(0xf446c1d0ceceeffa77e664bc78fba57853bda372d626a510062480375fa80e900000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xe21263c78b8fbd92c14f3a8864720523ef97a2be8bba33084b61984c9ae1df070fea0b660000000000000000000000000000000000000000000000000000000000000000, label = "f(sum((),uint256))") -> success(0x8b8fbd92c14f3a8864720523ef97a2be8bba33084b61984c9ae1df070fea0b660000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0x53dd74be000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000007, label = "a((uint256,())[])") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
// #[raw(0x0ee8b522, label = "envelope()") -> success(0x39ae21333ba0c0426b6ab9fed32717d96565c8b5a3c7a2d4be82f79158a2703a0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xfc0498ed, label = "boxed(())") -> success(0x)]
// #[raw(0x03063a6b0000000000000000000000000000000000000000000000000000000000000009, label = "outer(((()),uint256,()))") -> success(0x0000000000000000000000000000000000000000000000000000000000000009)]
// #[raw(0x8f228ff1, label = "descriptors()") -> success(0x00000000000000000000000000000000000000000000000000000000f6666a62f6666a629504361a53dff2947d3fe57941ab6216d0045a7600cc39e16322a2eb00000000000000000000000000000000000000000000000000000000f6666a6200000000000000000000000000000000000000000000000000000000ae04cf7dc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470)]
contract C {
    function r(row: Row) public returns (Row) {
        return row;
    }
    function g(x: G) public returns (G) {
        return x;
    }
    function o(x: One) public returns (One) {
        let u: () = Generic.from(x);
        return Generic.to(u);
    }
    function e(x: E) public returns (E) {
        return x;
    }
    function f(x: F) public returns (F) {
        return x;
    }
    function a(x: calldata<array<Row>>) public returns (Row) {
        return x[0];
    }
    function envelope() public returns (Envelope) {
        return .Hit(One(()));
    }
    function boxed(x: Box<()>) public returns (Box<()>) {
        return x;
    }
    function outer(x: Outer) public returns (Outer) {
        return x;
    }
    function descriptors() public returns (uint256, uint256, uint256, uint256, uint256) {
        return (uint256(selectorFor(@D)), uint256(keccakLit(sigStr(@D))),
            uint256(methodSelector(@O, @One)), uint256(scalarSelector(@O)),
            uint256(keccakLit(sigStr(@One))));
    }
}
