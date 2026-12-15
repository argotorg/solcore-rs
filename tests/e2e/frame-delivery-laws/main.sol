pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;
import { leanSphincsProofLength, leanSphincsVerifier, secp256k1ProofLength, secp256k1Verifier } from std.eip8141;

// Laws for grants, verdicts and claims.

function secpTestKey() returns (address) {
    return address(0x7e5f4552091a69125d5dfcb7b8c2659029395bdf);
}

// Reference result for a request and a grant scope.
function tableApproved(r: word, g: word) returns (word) {
    if (r == 1) {
        if (g == 1) {
            return 1;
        }
        if (g == 3) {
            return 1;
        }
        return 0;
    }
    if (r == 2) {
        if (g == 2) {
            return 2;
        }
        if (g == 3) {
            return 2;
        }
        return 0;
    }
    if (r == 3) {
        if (g == 3) {
            return 3;
        }
        return 0;
    }
    return 0;
}

contract FrameDeliveryLaws {
    // meet is intersection.
    // #[() -> 1]
    function meetIsIntersection() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                let g: Grant = grantFromScope(a);
                let h: Grant = grantFromScope(b);
                if (scopeWord(g & h) != (a & b)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // join is union.
    // #[() -> 1]
    function joinIsUnion() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                let g: Grant = grantFromScope(a);
                let h: Grant = grantFromScope(b);
                if (scopeWord(g | h) != (a | b)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // lattice laws, for all 64 triples.
    // #[() -> 1]
    function latticeLaws() public returns (uint256) {
        let ok: bool = true;
        let none: Grant = grantNone();
        let both: Grant = grantBoth();
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                for (let c: word = 0; c < 4; c += 1) {
                    let g: Grant = grantFromScope(a);
                    let h: Grant = grantFromScope(b);
                    let k: Grant = grantFromScope(c);
                    if (!((g & h) == (h & g))) {
                        ok = false;
                    }
                    if (!((g | h) == (h | g))) {
                        ok = false;
                    }
                    if (!(((g & h) & k) == (g & (h & k)))) {
                        ok = false;
                    }
                    if (!(((g | h) | k) == (g | (h | k)))) {
                        ok = false;
                    }
                    if (!((g & g) == g)) {
                        ok = false;
                    }
                    if (!((g | g) == g)) {
                        ok = false;
                    }
                    if (!((g & (g | h)) == g)) {
                        ok = false;
                    }
                    if (!((g | (g & h)) == g)) {
                        ok = false;
                    }
                    if (!((g & (h | k)) == ((g & h) | (g & k)))) {
                        ok = false;
                    }
                    if (!((g | none) == g)) {
                        ok = false;
                    }
                    if (!((g & both) == g)) {
                        ok = false;
                    }
                }
            }
        }
        return uint256(frombool(ok));
    }

    // scope words round-trip; the named grants have the documented words.
    // #[() -> 1]
    function scopeWordsRoundTrip() public returns (uint256) {
        let ok: bool = true;
        for (let w: word = 0; w < 4; w += 1) {
            if (scopeWord(grantFromScope(w)) != w) {
                ok = false;
            }
            let g: Grant = grantFromScope(w);
            if (!(grantFromScope(scopeWord(g)) == g)) {
                ok = false;
            }
        }
        if (scopeWord(grantNone()) != 0) {
            ok = false;
        }
        if (scopeWord(grantPayment()) != 1) {
            ok = false;
        }
        if (scopeWord(grantExecution()) != 2) {
            ok = false;
        }
        if (scopeWord(grantBoth()) != 3) {
            ok = false;
        }
        if (scopeWord(grantAllIf(true)) != 3) {
            ok = false;
        }
        if (scopeWord(grantAllIf(false)) != 0) {
            ok = false;
        }
        if (scopeWord(grantExecutionIf(true)) != 2) {
            ok = false;
        }
        if (scopeWord(grantPaymentIf(true)) != 1) {
            ok = false;
        }
        if (frombool(covers(grantBoth(), grantExecution())) != 1) {
            ok = false;
        }
        if (frombool(covers(grantExecution(), grantBoth())) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }

    // D1: the delivery decision against the table.
    // #[() -> 1]
    function deliveryTable() public returns (uint256) {
        let ok: bool = true;
        for (let r: word = 0; r < 4; r += 1) {
            for (let g: word = 0; g < 4; g += 1) {
                if (approvedScope(r, grantFromScope(g)) != tableApproved(r, g)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // D2: delivery respects meet.
    // #[() -> 1]
    function deliveryRespectsMeet() public returns (uint256) {
        let ok: bool = true;
        for (let r: word = 1; r < 4; r += 1) {
            for (let a: word = 0; a < 4; a += 1) {
                for (let b: word = 0; b < 4; b += 1) {
                    let g: Grant = grantFromScope(a);
                    let h: Grant = grantFromScope(b);
                    let both: word = frombool(approvedScope(r, g & h) != 0);
                    let each: word = frombool(approvedScope(r, g) != 0 && approvedScope(r, h) != 0);
                    if (both != each) {
                        ok = false;
                    }
                }
            }
        }
        return uint256(frombool(ok));
    }

    // D3: join is per scope.
    // #[() -> 1]
    function joinIsPerScope() public returns (uint256) {
        let ok: bool = true;
        if (approvedScope(3, grantExecution() | grantPayment()) != 3) {
            ok = false;
        }
        if (approvedScope(3, grantExecution()) != 0) {
            ok = false;
        }
        if (approvedScope(3, grantPayment()) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }

    // V1: verdicts conjoin, with `holds(true)` as the identity.
    // #[() -> 1]
    function verdictsConjoin() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 2; a += 1) {
            for (let b: word = 0; b < 2; b += 1) {
                let v: Verdict = holds(tobool(a)) & holds(tobool(b));
                if (frombool(held(v)) != (a & b)) {
                    ok = false;
                }
                if (!((holds(true) & holds(tobool(a))) == holds(tobool(a)))) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // C1: a claim made from a verifier type has that verifier's address, the
    // key's word and the message.
    // #[() -> 1]
    function claimOfFields() public returns (uint256) {
        let ok: bool = true;
        let k: bytes32 = bytes32(0x1234);
        let c: Claim = claimOf(@LeanSphincs, SphincsKey(k), Msg.SigHash);
        if (!(claimVerifier(c) == leanSphincsVerifier())) {
            ok = false;
        }
        if (!(claimKey(c) == k)) {
            ok = false;
        }
        match (claimMsg(c)) {
            case Msg.SigHash {
            }
            case Msg.Explicit(_) {
                ok = false;
            }
        }
        let s: Claim = claimOf(@Secp256k1, secpTestKey(), Msg.Explicit(bytes32(5)));
        if (!(claimVerifier(s) == secp256k1Verifier())) {
            ok = false;
        }
        if (!(claimKey(s) == bytes32(Typedef.rep(secpTestKey())))) {
            ok = false;
        }
        match (claimMsg(s)) {
            case Msg.SigHash {
                ok = false;
            }
            case Msg.Explicit(w) {
                if (!(w == bytes32(5))) {
                    ok = false;
                }
            }
        }
        if (!(Verifier.proofLength(@LeanSphincs) == leanSphincsProofLength())) {
            ok = false;
        }
        if (!(leanSphincsProofLength() == uint256(5682))) {
            ok = false;
        }
        if (!(Verifier.proofLength(@Secp256k1) == secp256k1ProofLength())) {
            ok = false;
        }
        if (!(secp256k1ProofLength() == uint256(65))) {
            ok = false;
        }
        return uint256(frombool(ok));
    }
}
