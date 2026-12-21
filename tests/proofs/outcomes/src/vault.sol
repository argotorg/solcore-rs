pragma solcore;

import * from std;
import * from std.dispatch;

// A deposit box: each account deposits and withdraws its own funds, and the
// total held never passes the cap.
contract Vault {
    cap: uint256;
    total: uint256;
    deposits: mapping(address => uint256);

    constructor() {
        cap = uint256(1000000);
    }

    // Add `amount` to the sender's deposit. The addition is checked: it reverts
    // with Panic(0x11) on overflow. Past the cap it reverts with CapExceeded().
    function deposit(amount: uint256) public {
        let who = msgSender();
        let next = total + amount;
        require(next <= cap, Error(0xa4875a49)); // CapExceeded()
        deposits[who] = deposits[who] + amount;
        total = next;
    }

    // Take `amount` back. Above the sender's deposit it reverts with
    // InsufficientDeposit().
    function withdraw(amount: uint256) public {
        let who = msgSender();
        require(amount <= deposits[who], Error(0x0e1eddda)); // InsufficientDeposit()
        deposits[who] = deposits[who] - amount;
        total = total - amount;
    }

    function totalDeposits() public returns (uint256) {
        return total;
    }
}
