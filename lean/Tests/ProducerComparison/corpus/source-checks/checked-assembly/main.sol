pragma solcore;

type Unit = ();
type Static = comptime<word>;

function getUnit() returns (Unit) {
    let u;
    return u;
}

function initialized() returns (word) {
    let v: Static = 7;
    return v;
}

function checked(n: word) returns (word) {
    let result: word;
    assembly {
        function two(x) -> a, b {
            a := x
            b := x
            if x {
                leave
            }
        }
        function one() -> a {
            a := 1
        }
        function none(x) {
            pop(x)
        }
        let a, b := two(n)
        a, b := two(b)
        if one() {
            none(a)
        }
        for {
            for {} 1 {} {
                break
            }
        } one() {} {
            switch one()
            case 0 {
                continue
            }
            default {
                break
            }
        }
        switch n
        case 0 {
            stop()
        }
        default {
            result := a
        }
    }
    return result;
}
