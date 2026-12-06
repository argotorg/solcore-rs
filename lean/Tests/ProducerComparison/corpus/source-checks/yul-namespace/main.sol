pragma solcore;

function source(p: word) {
    let v: word = 1;
    assembly {
        function p() {}
        if 1 {
            function v() {}
        }
    }
}

function sameBlock() {
    assembly {
        let a := 1
        function a() {}
        function b() {}
        let b := 2
    }
}

function nested() {
    assembly {
        let v := 1
        {
            function v() {}
        }
        {
            let f := 2
        }
        function f() {}
    }
}

function headers() {
    assembly {
        function sibling() {}
        function p(sibling) {}
        function r() -> sibling {}
        function own(own) {}
        function nestedName(x) {
            function x() {}
        }
    }
}
