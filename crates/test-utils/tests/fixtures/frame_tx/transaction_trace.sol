pragma solcore;
contract C {
    function main() returns (word) {
        let a: word;
        assembly {
            a := txtrace(7, 9)
            eventdatacopy(1, 2, 3, 4)
        }
        return a;
    }
}
