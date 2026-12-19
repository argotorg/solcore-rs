pragma solcore;

import * from std;
import * from std.dispatch;

contract Strings {
    // The 33- and 65-byte literals split a UTF-8 character between words.
    // #[(0) -> revert(0x)]
    // #[(1) -> revert(0x61)]
    // #[(32) -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f70717273747576)]
    // #[(33) -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f707172737475c3a9)]
    // #[(64) -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f707172737475764142434445464748494a4b4c4d4e4f5051525354555630313233343536373839)]
    // #[(65) -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f707172737475764142434445464748494a4b4c4d4e4f50515253545556303132333435363738c285)]
    // #[(100) -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f707172737475764142434445464748494a4b4c4d4e4f50515253545556303132333435363738397778797a4142434445464748494a4b4c4d4e4f505152535455565758595a3031f09f9880)]
    // #[(2) -> revert(0xc3a9)]
    // #[(3) -> revert(0xc285)]
    // #[(4) -> revert(0xf09f9880)]
    function fail(n: uint256) public {
        match (Typedef.rep(n)) {
            case 0 {
                revertLit("");
            }
            case 1 {
                revertLit("a");
            }
            case 32 {
                revertLit("0123456789abcdefghijklmnopqrstuv");
            }
            case 33 {
                revertLit("0123456789abcdefghijklmnopqrstué");
            }
            case 64 {
                revertLit("0123456789abcdefghijklmnopqrstuvABCDEFGHIJKLMNOPQRSTUV0123456789");
            }
            case 65 {
                revertLit("0123456789abcdefghijklmnopqrstuvABCDEFGHIJKLMNOPQRSTUV012345678");
            }
            case 100 {
                revertLit("0123456789abcdefghijklmnopqrstuvABCDEFGHIJKLMNOPQRSTUV0123456789wxyzABCDEFGHIJKLMNOPQRSTUVWXYZ01😀");
            }
            case 2 {
                revertLit("é");
            }
            case 3 {
                revertLit("");
            }
            case 4 {
                revertLit("😀");
            }
            case _ {}
        }
    }

    // U+00E9, U+0085, and U+1F600 in source order.
    // #[(0) -> (2, 0xe9076b2429006c3cfc23780a3ab7db373ff2200f3ee9a6c58ef84bd1c9118372)]
    // #[(1) -> (2, 0x81b5f878430851f6228024df4afbb28c3569bd33b07bd5b94353c761f52b388c)]
    // #[(2) -> (4, 0x367c272ea502ac6e9f085c1baddc52d0ac0224f1b7d1e8621202620efa3ba084)]
    function measure(n: uint256) public returns (uint256, uint256) {
        match (Typedef.rep(n)) {
            case 0 {
                return (uint256(strlenLit("é")), uint256(keccakLit("é")));
            }
            case 1 {
                return (uint256(strlenLit("")), uint256(keccakLit("")));
            }
            case 2 {
                return (uint256(strlenLit("😀")), uint256(keccakLit("😀")));
            }
            case _ {
                return (uint256(0), uint256(0));
            }
        }
    }

    // #[() -> revert(0x303132333435363738396162636465666768696a6b6c6d6e6f707172737475c3a9c285f09f9880)]
    function materialized() public {
        require(false, concatLit("0123456789abcdefghijklmnopqrstué", "😀"));
    }

    // #[() -> 0xc3a9c285f09f9880000000000000000000000000000000000000000000000000]
    function assemblyWord() public returns (uint256) {
        let value: word;
        assembly {
            value := "é😀"
        }
        return uint256(value);
    }
}
