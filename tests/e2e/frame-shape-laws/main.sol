pragma solcore;

import * from std;
import * from std.dispatch;
import { frameModeAssert } from std.eip7906;
import * from std.frame;

// Match frame lists through a TxView backed by packed test data.

// One frame list for the shape tests: frame j is byte j of `packed` (bits 0-1
// mode, bits 2-3 requested scope, bit 4 "target is this account",
// bit 5 ASSERT mode).
enum FakeFrames {
    FakeFrames(word, uint256, uint256)
}

function ownTestAddress() returns (address) {
    return address(0xacc0);
}

function otherTestAddress() returns (address) {
    return address(0xbeef);
}

function symbolCount() returns (word) {
    return 11;
}

function frameByte(packed: word, index: word) returns (word) {
    return (packed >> (index * 8)) & 0xff;
}

function frameByteScope(encoded: word) returns (word) {
    return (encoded >> 2) & 3;
}

function frameByteTargetsSelf(encoded: word) returns (bool) {
    return ((encoded >> 4) & 1) == 1;
}

function fakeByte(f: FakeFrames, i: uint256) returns (word) {
    match (f) {
        case FakeFrames(packed, _, _) {
            return frameByte(packed, Typedef.rep(i));
        }
    }
}

impl TxView<FakeFrames> {
    function sigHash(ctx: FakeFrames) returns (bytes32) {
        return bytes32(0);
    }
    function sender(ctx: FakeFrames) returns (address) {
        return address(0);
    }
    function maxFee(ctx: FakeFrames) returns (uint256) {
        return 0;
    }
    function frameCount(ctx: FakeFrames) returns (uint256) {
        match (ctx) {
            case FakeFrames(_, n, _) {
                return n;
            }
        }
    }
    function current(ctx: FakeFrames) returns (uint256) {
        match (ctx) {
            case FakeFrames(_, _, c) {
                return c;
            }
        }
    }
    function frameMode(ctx: FakeFrames, i: uint256) returns (word) {
        if ((fakeByte(ctx, i) & 0x20) != 0) {
            return frameModeAssert();
        }
        return fakeByte(ctx, i) & 3;
    }
    function frameTarget(ctx: FakeFrames, i: uint256) returns (address) {
        if (frameByteTargetsSelf(fakeByte(ctx, i))) {
            return ownTestAddress();
        }
        return otherTestAddress();
    }
    function frameScope(ctx: FakeFrames, i: uint256) returns (word) {
        return frameByteScope(fakeByte(ctx, i));
    }
    function frameValue(ctx: FakeFrames, i: uint256) returns (uint256) {
        return 0;
    }
    function frameWord(ctx: FakeFrames, i: uint256, offset: uint256) returns (word) {
        return 0;
    }
    function thisAddress(ctx: FakeFrames) returns (address) {
        return ownTestAddress();
    }
    function hasClaim(ctx: FakeFrames, claim: Claim) returns (bool) {
        return false;
    }
}

// The byte of frame symbol `s` (0 DEFAULT, 1 SENDER, 2 PROOF, then VERIFY with
// scope (s - 3) / 2 and target self when (s - 3) % 2 is 1).
function symbolByte(s: word) returns (word) {
    if (s == 0) {
        return 0;
    }
    if (s == 1) {
        return 2;
    }
    if (s == 2) {
        return 3;
    }
    let k: word = s - 3;
    return 1 | ((k / 2) << 2) | ((k % 2) << 4);
}

// Reference predicates: the number of leading PROOF frames, then a direct
// reading of the rules.
function leadingProofs(packed: word, n: word) returns (word) {
    let a: word = 0;
    let go: bool = true;
    for (; go;) {
        go = false;
        if (a < n) {
            if (((packed >> (a * 8)) & 3) == 3) {
                a = a + 1;
                go = true;
            }
        }
    }
    return a;
}

// Every frame from `from` on is DEFAULT (0) or SENDER (2).
function onlyActions(packed: word, n: word, from: word) returns (bool) {
    let ok: bool = true;
    for (let j: word = from; j < n; j += 1) {
        let m: word = (packed >> (j * 8)) & 3;
        if (m == 1) {
            ok = false;
        }
        if (m == 3) {
            ok = false;
        }
    }
    return ok;
}

function refSelfPaid(packed: word, n: word, cur: word) returns (bool) {
    let a: word = leadingProofs(packed, n);
    if (a < n) {
        let b: word = frameByte(packed, a);
        if ((b & 3) == 1) {
            if (frameByteScope(b) == 3) {
                if (frameByteTargetsSelf(b)) {
                    if (a == cur) {
                        return onlyActions(packed, n, a + 1);
                    }
                }
            }
        }
    }
    return false;
}

function refSponsored(packed: word, n: word, cur: word) returns (bool) {
    let a: word = leadingProofs(packed, n);
    if (a + 1 < n) {
        let b: word = frameByte(packed, a);
        if ((b & 3) == 1) {
            if (frameByteScope(b) == 2) {
                if (((b >> 4) & 1) == 1) {
                    if (a == cur) {
                        let y: word = frameByte(packed, a + 1);
                        if ((y & 3) == 1) {
                            if (frameByteScope(y) == 1) {
                                return onlyActions(packed, n, a + 2);
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

// Checks each match against the reference and verifies the case and match totals.
function checkShapeSlice(n: word, first: word, expectedCases: word, expectedSelfPaid: word, expectedSponsored: word) returns (uint256) {
    let total: word = 1;
    for (let i: word = 0; i < n; i += 1) {
        total = total * symbolCount();
    }
    // `first` below 11 restricts the lists to those whose frame 0 has that symbol.
    let step: word = 1;
    let start: word = 0;
    if (first < symbolCount()) {
        step = symbolCount();
        start = first;
    }
    let cases: word = 0;
    let selfPaid: word = 0;
    let sponsored: word = 0;
    let either: word = 0;
    let ok: bool = true;
    for (let x: word = start; x < total; x += step) {
        let packed: word = 0;
        let rest: word = x;
        for (let j: word = 0; j < n; j += 1) {
            packed = packed | (symbolByte(rest % symbolCount()) << (j * 8));
            rest = rest / symbolCount();
        }
        for (let cur: word = 0; cur < n; cur += 1) {
            if (((packed >> (cur * 8)) & 3) == 1) {
                cases += 1;
                let f: FakeFrames = FakeFrames(packed, uint256(n), uint256(cur));
                let sp: bool = Shape.matches(@SelfPaid, f);
                let sd: bool = Shape.matches(@Sponsored, f);
                let se: bool = Shape.matches(@SelfOrSponsored, f);
                let rp: bool = refSelfPaid(packed, n, cur);
                let rd: bool = refSponsored(packed, n, cur);
                if (frombool(sp) != frombool(rp)) {
                    ok = false;
                }
                if (frombool(sd) != frombool(rd)) {
                    ok = false;
                }
                if (frombool(se) != frombool(rp || rd)) {
                    ok = false;
                }
                selfPaid += frombool(sp);
                sponsored += frombool(sd);
                either += frombool(se);
            }
        }
    }
    if (cases != expectedCases) {
        ok = false;
    }
    if (selfPaid != expectedSelfPaid) {
        ok = false;
    }
    if (sponsored != expectedSponsored) {
        ok = false;
    }
    if (either != expectedSelfPaid + expectedSponsored) {
        ok = false;
    }
    return uint256(frombool(ok));
}

contract FrameShapeLaws {
    // Each length-three slice fixes the symbol of the first frame to bound call gas.
    // The slices cover 2,904 lists with seven self-paid and six sponsored matches.
    // #[(1, 11, 8, 1, 0) -> 1]
    // #[(2, 11, 176, 3, 2) -> 1]
    // #[(3, 0, 176, 0, 0) -> 1]
    // #[(3, 1, 176, 0, 0) -> 1]
    // #[(3, 2, 176, 3, 2) -> 1]
    // #[(3, 3, 297, 0, 0) -> 1]
    // #[(3, 4, 297, 0, 0) -> 1]
    // #[(3, 5, 297, 0, 0) -> 1]
    // #[(3, 6, 297, 0, 0) -> 1]
    // #[(3, 7, 297, 0, 0) -> 1]
    // #[(3, 8, 297, 0, 4) -> 1]
    // #[(3, 9, 297, 0, 0) -> 1]
    // #[(3, 10, 297, 4, 0) -> 1]
    function checkSlice(n: uint256, first: uint256, expectedCases: uint256, expectedSelfPaid: uint256, expectedSponsored: uint256) public returns (uint256) {
        return checkShapeSlice(Typedef.rep(n), Typedef.rep(first), Typedef.rep(expectedCases), Typedef.rep(expectedSelfPaid), Typedef.rep(expectedSponsored));
    }

    // The same transactions match before a trailing ASSERT frame is added.
    // #[() -> 1]
    function standardShapesRefuseTrailingAssert() public returns (uint256) {
        let selfPaid = FakeFrames(0x001d, 2, 0);
        let sponsored = FakeFrames(0x000519, 3, 0);
        let selfPaidWithAssert = FakeFrames(0x20001d, 3, 0);
        let sponsoredWithAssert = FakeFrames(0x20000519, 4, 0);
        return uint256(frombool(
                Shape.matches(@SelfPaid, selfPaid) &&
                Shape.matches(@Sponsored, sponsored) &&
                Shape.matches(@SelfOrSponsored, selfPaid) &&
                Shape.matches(@SelfOrSponsored, sponsored) &&
                !Shape.matches(@SelfPaid, selfPaidWithAssert) &&
                !Shape.matches(@Sponsored, sponsoredWithAssert) &&
                !Shape.matches(@SelfOrSponsored, selfPaidWithAssert) &&
                !Shape.matches(@SelfOrSponsored, sponsoredWithAssert)
            ));
    }

    // #[() -> 1]
    function standardShapesAreWellFormed() public returns (uint256) {
        let ok: bool = true;
        if (Shape.violation(@SelfPaid) != 0) {
            ok = false;
        }
        if (Shape.violation(@Sponsored) != 0) {
            ok = false;
        }
        if (Shape.violation(@SelfOrSponsored) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }
}
