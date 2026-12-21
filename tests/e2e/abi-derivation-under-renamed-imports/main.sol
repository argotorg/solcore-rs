pragma solcore;

import * from std;
import * from std.dispatch;
import * from types;

// #[scenario("abi_derivation_under_renamed_imports")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0x1def993a5e1331e0b0cf9596f31b4ecaa4d4d045bc6de1b91d2401dff29221cab1c175b40000000000000000000000000000000000000000000000000000000000000009, label = "rtS2(P(9)): static sum, inline -> returns input unchanged") -> success(0x5e1331e0b0cf9596f31b4ecaa4d4d045bc6de1b91d2401dff29221cab1c175b40000000000000000000000000000000000000000000000000000000000000009)]
// #[raw(0x1def993a5dcad53f88dc9d20c351c1bb58593dde38a673b5308c8751aaeb91edd8c979520000000000000000000000000000000000000000000000000000000000000008, label = "rtS2(Q(8)): static sum, inline -> returns input unchanged") -> success(0x5dcad53f88dc9d20c351c1bb58593dde38a673b5308c8751aaeb91edd8c979520000000000000000000000000000000000000000000000000000000000000008)]
contract C {
    constructor() {}

    function rtS2(x: S2) public returns (S2) {
        return x;
    }
}
