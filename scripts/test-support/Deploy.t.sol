// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

import {IToken} from "./IToken.sol";

interface Vm {
    function readLine(string calldata path) external returns (string memory);
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function expectEmit(bool, bool, bool, bool, address) external;
}

contract DeployTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event Transfer(address indexed from, address indexed to, uint256 amount);

    function testTransfer() public {
        bytes memory code = vm.parseBytes(vm.readLine("Token.hex"));
        address deployed;
        assembly {
            deployed := create(0, add(code, 32), mload(code))
        }
        require(deployed.code.length > 0, "deployment failed");

        IToken token = IToken(deployed);
        address recipient = address(0xB0B);
        require(token.balanceOf(address(this)) == 1000, "initial balance");
        vm.expectEmit(true, true, false, true, deployed);
        emit Transfer(address(this), recipient, 100);
        token.transfer(recipient, 100);
        require(token.balanceOf(address(this)) == 900, "sender balance");
        require(token.balanceOf(recipient) == 100, "recipient balance");
    }
}
