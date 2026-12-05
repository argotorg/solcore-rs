pragma solcore;

function bad() {
    assembly {
        function none() {}
        function two() -> a, b {}
        let x := stop()
        x := invalid()
        let y, z := revert(0, 0)
        let a := two()
        a := none()
        pop(revert(0, 0))
        pop(selfdestruct(0))
        pop(none())
        pop(two())
        if none() {}
        for {} two() {} {}
        switch stop()
        case 0 {}
        two()
        add(1, 2)
    }
}
