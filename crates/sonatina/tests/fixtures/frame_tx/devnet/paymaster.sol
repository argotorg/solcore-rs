pragma solcore;

import * from std;
import * from std.dispatch;
import { call, gas, calldatasize, log2, mstore, revert_, timestamp, txparam, hasclaim } from std.opcodes;
import { txParamSigHash, entryPoint, approvePayment } from std.eip8141;

contract Paymaster {
    signer: address;
    pendingTo: address;
    pendingAmount: uint256;
    pendingReadyAt: uint256;
    verifier: address;

    constructor(owner_: address, verifier_: address) payable {
        require(owner_ != address(0) && verifier_ != address(0), Error(0xd92e233d)); // ZeroAddress()
        signer = owner_;
        verifier = verifier_;
    }

    fallback() payable {
        if (calldatasize() != 0) {
            revert_(0, 0);
        }
        if (msgValue() == 0) {
            if (msgSender() != entryPoint()) {
                revert_(0, 0);
            }
            require(tobool(hasclaim(Typedef.rep(verifier), Typedef.rep(signer), txparam(txParamSigHash()))), Error(0x09bde339)); // InvalidProof()
            let scope: word = approvePayment();
            assembly {
                approve(0, 0, scope)
            }
        }
    }

    function owner() public returns (address) {
        return signer;
    }

    function pendingWithdrawalTo() public returns (address) {
        return pendingTo;
    }

    function pendingWithdrawalAmount() public returns (uint256) {
        return pendingAmount;
    }

    function pendingWithdrawalReadyAt() public returns (uint256) {
        return pendingReadyAt;
    }

    function secp256k1Verifier() public returns (address) {
        return verifier;
    }

    function WITHDRAWAL_DELAY() public returns (uint256) {
        return 43200;
    }

    function requestWithdrawal(to: address, amount: uint256) public {
        require(msgSender() == signer, Error(0x30cd7471)); // NotOwner()
        require(to != address(0), Error(0xd92e233d)); // ZeroAddress()
        let readyAt: uint256 = uint256(timestamp()) + WITHDRAWAL_DELAY();
        pendingTo = to;
        pendingAmount = amount;
        pendingReadyAt = readyAt;
        // WithdrawalRequested(address,uint256,uint256), with the destination indexed.
        mstore(0, Typedef.rep(amount));
        mstore(32, Typedef.rep(readyAt));
        log2(0, 64, keccakLit("WithdrawalRequested(address,uint256,uint256)"), Typedef.rep(to));
    }

    function executeWithdrawal() public {
        require(msgSender() == signer, Error(0x30cd7471)); // NotOwner()
        let to: address = pendingTo;
        let amount: uint256 = pendingAmount;
        let readyAt: uint256 = pendingReadyAt;
        require(readyAt != 0, Error(0x9121b84f)); // NoPendingWithdrawal()
        require(uint256(timestamp()) >= readyAt, Error(0x0f2ca6e7)); // WithdrawalNotReady()
        pendingTo = address(0);
        pendingAmount = 0;
        pendingReadyAt = 0;
        require(call(gas(), Typedef.rep(to), Typedef.rep(amount), 0, 0, 0, 0) != 0, Error(0x90b8ec18)); // TransferFailed()
        // WithdrawalExecuted(address,uint256), with the destination indexed.
        mstore(0, Typedef.rep(amount));
        log2(0, 32, keccakLit("WithdrawalExecuted(address,uint256)"), Typedef.rep(to));
    }
}
