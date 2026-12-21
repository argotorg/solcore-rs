pragma solcore;

function shadows(x: word) returns (word) {
    let x: word = x;
    assembly {
        let outer := x
        function one(outer) -> result {
            let outer := outer
            result := outer
        }
        function two(outer) -> result {
            function x() -> v {
                v := 1
            }
            result := add(outer, x())
        }
        {
            function one(outer) -> result {
                result := outer
            }
            x := one(x)
        }
        x := two(one(outer))
    }
    return x;
}

function scopes() {
    assembly {
        {
            function later() {}
        }
        let later := 1
        for {
            let i := 0
        } lt(i, 1) {
            i := add(i, 1)
        } {
            function f() {}
            f()
        }
        {
            function i() {}
            i()
        }
        for {
            for {} 0 {
                function post() {}
            } {
                function body() {}
            }
        } 0 {} {}
    }
}

function independentLists() {
    assembly {
        function pair(v) -> a, b {
            a := v
            b := v
        }
        let a, b := pair(0)
        a, b := pair(b)
        function later() {}
    }
    let later: word = 1;
}

function words(n: word) {
    assembly {
        pop(memoryguard(0))
        pop(memoryguard(0x80))
        pop(115792089237316195423570985008687907853269984665640564039457584007913129639935)
        pop(0x0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
        let exact := "12345678901234567890123456789012"
        let bytes := "123456789012345678901234567890é"
        switch n
        case 0 {}
        case "A" {}
        case 0x41 {}
        switch n
        case false {}
    }
}

function symbols() {
    assembly {
        pop(datasize("object_name_longer_than_thirty_two_bytes"))
        pop(dataoffset("object_name_longer_than_thirty_two_bytes"))
        pop(loadimmutable("immutable_key_longer_than_thirty_two_bytes"))
        setimmutable(0, "immutable_key_longer_than_thirty_two_bytes", 0)
        pop(linkersymbol("library_name_longer_than_thirty_two_bytes"))
    }
}
