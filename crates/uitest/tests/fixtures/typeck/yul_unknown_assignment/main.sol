pragma solcore;

function writes(known: word) {
    assembly {
        function pair() -> a, b {
            a := 1
            b := 2
        }
        missing := 7
        known, missingSecond := pair()
        if known {
            beforeLet := 1
            let beforeLet := 2
        }
        for {
            let i := known
        } i {
            postOnly := i
        } {
            bodyOnly := i
        }
        i := 0
        switch known
        case 0 {
            let inCase := 1
        }
        default {
            inCase := 2
        }
        let outer := 0
        function isolated() {
            outer := 1
        }
    }
}
