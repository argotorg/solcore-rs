pragma solcore;

function outside() {
    assembly {
        break
        if 1 {
            continue
        }
    }
}

function regions() {
    assembly {
        for {
            if 1 {
                break
            }
        } 0 {
            continue
        } {}
        for {
            continue
        } 0 {
            if 1 {
                break
            }
        } {}
        for {} 1 {} {
            function f() {
                continue
            }
            for {
                break
            } 1 {
                continue
            } {}
        }
    }
}
