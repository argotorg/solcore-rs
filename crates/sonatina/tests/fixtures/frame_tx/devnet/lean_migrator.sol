// Self-call migration receives a new leanSPHINCS claim key (keccak256 of the
// 36-byte public key) and delegate in the first two calldata words.
// Keep key in storage slot 0 here and in LeanAccount.
pragma solcore;

import * from std;
import * from std.dispatch;
import { address as currentAddress, calldataload, calldatasize, revert_, setselfdelegate } from std.opcodes;

contract LeanMigrator {
    key: bytes32;

    fallback() payable {
        if (Typedef.rep(msgSender()) != currentAddress() || calldatasize()<64) {
                revert_(0, 0);
            }
            key = bytes32(calldataload(0));
            setselfdelegate(calldataload(32));
        }
    }
