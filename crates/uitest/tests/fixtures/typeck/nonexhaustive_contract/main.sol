pragma solcore;

contract C {
    enum Flag {
        Off,
        On
    }

    function pick(x: Flag) returns (word) {
        match (x) {
            case Flag.Off {
                return 0;
            }
        }
    }

    function main() returns (word) {
        return 0;
    }
}
