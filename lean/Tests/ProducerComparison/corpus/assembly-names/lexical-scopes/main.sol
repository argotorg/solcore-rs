pragma solcore;

function assemblyLexicalScopes(flag: bool) returns (word) {
        let x: word = 0;
        if (flag) {
            x = 7;
        } else {}
        let result: word = 0;
        assembly {
            {
                let x := add(x, 1)
                result := x
            }
            for {
                let x := 0
            } lt(x, 2) {
                x := add(x, 1)
            } {
                result := add(result, x)
            }
            if x {
                let x := 90
                result := add(result, 1)
            }
            switch x
            case 7 {
                let x := 3
                result := add(result, x)
            }
            default {
                let x := 4
                result := add(result, x)
            }
            function addTwo(value) -> result {
                result := add(value, 2)
            }
            result := add(result, addTwo(6))
            x := add(x, 1)
        }
        return result;
    }
