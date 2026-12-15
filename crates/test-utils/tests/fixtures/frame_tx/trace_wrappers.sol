pragma solcore;
import * from std;
import { txtrace, eventdatacopy } from std.opcodes;
import { frameModeAssert, txTraceEventDataLength } from std.eip7906;

contract Trace {
    function main() returns (word) {
        let size: word = txtrace(txTraceEventDataLength(), 0);
        eventdatacopy(0, 128, 0, size);
        return frameModeAssert();
    }
}
