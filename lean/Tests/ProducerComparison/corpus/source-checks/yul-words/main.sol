pragma solcore;

function cases(n: word) {
    assembly {
        switch n
        case 1 {}
        case 0x01 {}
        case true {}
        switch n
        case false {}
        case "" {}
        switch n
        case "A" {}
        case 0x4100000000000000000000000000000000000000000000000000000000000000 {}
    }
}

function initializer() {
    assembly {
        for {
            function f() {}
            if 1 {
                function g() {}
            }
        } 0 {} {}
    }
}

function guards(n: word) {
    assembly {
        pop(memoryguard(n))
        pop(memoryguard(true))
        pop(memoryguard(add(1, 2)))
    }
}

function words(n: word) {
    assembly {
        pop(115792089237316195423570985008687907853269984665640564039457584007913129639936)
        switch n
        case 0x10000000000000000000000000000000000000000000000000000000000000000 {}
        case "123456789012345678901234567890123" {}
        let live := "1234567890123456789012345678901é"
        setimmutable(0, "id", "123456789012345678901234567890123")
        stop()
        let dead := "123456789012345678901234567890123"
    }
}
