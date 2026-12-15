pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;
import { leanSphincsVerifier } from std.eip8141;

// A fake transaction: (signature hash, the one key whose claim it proves).
enum FakeTx {
    FakeTx(bytes32, bytes32)
}

// The word a message stands for: the signature hash, or the explicit word.
function fakeMessage(t: FakeTx, m: Msg) returns (bytes32) {
    match (m) {
        case Msg.SigHash {
            match (t) {
                case FakeTx(h, _) {
                    return h;
                }
            }
        }
        case Msg.Explicit(w) {
            return w;
        }
    }
}

impl TxView<FakeTx> {
    function sigHash(ctx: FakeTx) returns (bytes32) {
        match (ctx) {
            case FakeTx(h, _) {
                return h;
            }
        }
    }
    function sender(ctx: FakeTx) returns (address) {
        return address(0);
    }
    function maxFee(ctx: FakeTx) returns (uint256) {
        return 0;
    }
    function frameCount(ctx: FakeTx) returns (uint256) {
        return 0;
    }
    function current(ctx: FakeTx) returns (uint256) {
        return 0;
    }
    function frameMode(ctx: FakeTx, i: uint256) returns (word) {
        return 0;
    }
    function frameTarget(ctx: FakeTx, i: uint256) returns (address) {
        return address(0);
    }
    function frameScope(ctx: FakeTx, i: uint256) returns (word) {
        return 0;
    }
    function frameValue(ctx: FakeTx, i: uint256) returns (uint256) {
        return 0;
    }
    function frameWord(ctx: FakeTx, i: uint256, offset: uint256) returns (word) {
        return 0;
    }
    function thisAddress(ctx: FakeTx) returns (address) {
        return address(0);
    }
    // True exactly for (the leanSPHINCS verifier, the proven key, the
    // signature hash).
    function hasClaim(ctx: FakeTx, claim: Claim) returns (bool) {
        match (ctx) {
            case FakeTx(h, key) {
                if (claimVerifier(claim) == leanSphincsVerifier()) {
                    if (claimKey(claim) == key) {
                        return fakeMessage(ctx, claimMsg(claim)) == h;
                    }
                }
                return false;
            }
        }
    }
}

// The policy of the account: the owner's leanSPHINCS claim key (keccak256 of
// the 36-byte public key) signed this transaction's signature hash.
function ownerSigned<c>(tx: c, keyHash: SphincsKey) returns (bool) where c: TxView {
    return proves(tx, @LeanSphincs, keyHash, Msg.SigHash);
}

contract PolicyTest {
    // #[() -> 1]
    function ownerKeyApproves() public returns (uint256) {
        return uint256(frombool(ownerSigned(FakeTx(bytes32(1), bytes32(7)), SphincsKey(bytes32(7)))));
    }

    // #[() -> 0]
    function otherKeyDoesNot() public returns (uint256) {
        return uint256(frombool(ownerSigned(FakeTx(bytes32(1), bytes32(7)), SphincsKey(bytes32(8)))));
    }

    // #[() -> 1]
    function explicitHashIsTheSameClaim() public returns (uint256) {
        let f: FakeTx = FakeTx(bytes32(1), bytes32(7));
        return uint256(frombool(proves(f, @LeanSphincs, SphincsKey(bytes32(7)), Msg.Explicit(bytes32(1)))));
    }

    // #[() -> 0]
    function zeroIsNotTheSignatureHash() public returns (uint256) {
        let f: FakeTx = FakeTx(bytes32(1), bytes32(7));
        return uint256(frombool(proves(f, @LeanSphincs, SphincsKey(bytes32(7)), Msg.Explicit(bytes32(0)))));
    }
}
