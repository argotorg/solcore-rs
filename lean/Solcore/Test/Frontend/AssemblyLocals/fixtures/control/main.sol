pragma solcore;

function control(a: word) returns (word) {
    let res;
    assembly {
        res := 0
        for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
            switch i
            case 0 { continue }
            case 3 { break }
            default {
                let x, y := pair(a, i)
                res := add(res, add(x, y))
            }
        }
        function pair(a, b) -> x, y { x := a y := b leave }
    }
    return res;
}
