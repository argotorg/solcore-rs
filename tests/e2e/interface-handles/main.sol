pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.external;

// Handles in public signatures: the ABI sees each handle as an `address`.
interface ICounter {
    function add(x: uint256, y: uint256) returns (uint256);
}

interface IEcho {
    function echo(h: ICounter) returns (ICounter);
}

// #[scenario("interface_handles")]
// The constructor receives the handle as an ABI address.
// #[deploy(0x00000000000000000000000000000000000000000000000000000000000000ab) -> success]
// #[raw(0x9fa6a6e3, label = "current() -> 0xab") -> success(0x00000000000000000000000000000000000000000000000000000000000000ab)]
// #[raw(0x03438dd000000000000000000000000000000000000000000000000000000000000000cd, label = "swap(0xcd) -> 0xab") -> success(0x00000000000000000000000000000000000000000000000000000000000000ab)]
// #[raw(0x9fa6a6e3, label = "current() -> 0xcd") -> success(0x00000000000000000000000000000000000000000000000000000000000000cd)]
// #[raw(0x03438dd00000000000000000000000010000000000000000000000000000000000000000, label = "swap(dirty address) reverts with DirtyHigherBitsForAddress()") -> revert(0x7cc04fa7)]
// #[raw(0x6643a628, label = "roundTrip() passes handles through calldata and return data") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
contract Vault implements ICounter, IEcho {
    token: ICounter;

    constructor(t: ICounter) {
        token = t;
    }

    function current() public returns (ICounter) {
        return token;
    }

    function swap(t: ICounter) public returns (ICounter) {
        let old = token;
        token = t;
        return old;
    }

    function add(x: uint256, y: uint256) public returns (uint256) {
        return x + y;
    }

    function echo(h: ICounter) public returns (ICounter) {
        return h;
    }

    // The contract calls itself: `echo` takes and returns a handle, and the
    // handle it returns is then used for a call.
    function roundTrip() public returns (bool) {
        let me = ICounter(thisAddress());
        let back = IEcho.echo(IEcho(thisAddress()), me);
        return back == me && ICounter.add(back, 2, 3) == 5;
    }
}
