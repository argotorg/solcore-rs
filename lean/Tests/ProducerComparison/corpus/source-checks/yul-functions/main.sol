pragma solcore;

function bad() {
    assembly {
        function f() {}
        function f() {}
    }
}
