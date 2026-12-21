pragma solcore;

function writes(input: word) returns (word) {
    let result: word;
    assembly {
        function pair(p) -> a, b {
            p := add(p, 1)
            a := p
            b := p
        }
        let y := 0
        result, y := pair(input)
        if y {
            input := y
            {
                y := input
            }
        }
        for {
            let i := y
        } i {
            i := sub(i, 1)
        } {
            y := i
        }
        switch input
        case 0 {
            result := y
        }
        default {
            y, result := pair(input)
        }
    }
    return result;
}
