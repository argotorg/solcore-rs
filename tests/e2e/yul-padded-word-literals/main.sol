pragma solcore;

// #[scenario("padded_word_literals")]
// #[deploy(0x) -> success]
// #[raw(0x00, label = "65 hexadecimal zeros") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0x01, label = "padded hexadecimal one") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0x02, label = "padded hexadecimal maximum") -> success(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)]
// #[raw(0x03, label = "padded decimal one") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0x04, label = "padded decimal maximum") -> success(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)]
contract C {
    function main() {
        assembly {
            switch byte(0, calldataload(0))
            case 0 {
                mstore(0, 0x00000000000000000000000000000000000000000000000000000000000000000)
            }
            case 1 {
                mstore(0, 0x00000000000000000000000000000000000000000000000000000000000000001)
            }
            case 2 {
                mstore(0, 0x0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
            }
            case 3 {
                mstore(0, 00000000000000000000000000000000000000000000000000000000000000000000000000000001)
            }
            case 4 {
                mstore(0, 0115792089237316195423570985008687907853269984665640564039457584007913129639935)
            }
            return (0, 32)
        }
    }
}
