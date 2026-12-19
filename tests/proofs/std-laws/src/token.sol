pragma solcore;

// A token in the style of the playground's playground/src/examples/workshop-solution/Token.sol
// and events.sol, written for proofs/StdProofsTest/Token.lean: its methods are proved with std's
// laws alone. Core Solidity has no events yet, so transfer writes its log with log3.
import * from std;
// std.dispatch routes each call to the matching public function.
import * from std.dispatch;
import { log3, mstore } from std.opcodes;

// topic runs at compile time, as in the playground's token.
function topic(comptime signature: string) returns (comptime<bytes32>) {
    return bytes32(keccakLit(signature));
}

contract Token {
    balances: mapping(address => uint256);

    function transfer(to: address, amount: uint256) returns (bool) {
        let from = msgSender();
        require(balances[from] >= amount, Error(0xf4d678b8)); // InsufficientBalance()
        balances[from] = balances[from] - amount;
        balances[to] = balances[to] + amount;
        mstore(0, Typedef.rep(amount));
        log3(0, 32, Typedef.rep(topic("Transfer(address,address,uint256)")), Typedef.rep(from), Typedef.rep(to));
        return true;
    }

    function share(a: uint256, b: uint256, c: uint256) returns (uint256) {
        return a * b / c;
    }
}
