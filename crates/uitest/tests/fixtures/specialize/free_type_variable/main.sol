pragma solcore;

function leak<a>() returns (a) {
    let y: a = leak();
    return y;
}

contract C {
    function main() public {
        let x = leak();
        return ();
    }
}
