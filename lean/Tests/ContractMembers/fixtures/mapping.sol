pragma solcore;
import * from std;
import * from std.dispatch;
contract ByKey {
    entries: mapping(word => word);
    function handle() returns (storage<mapping(word => word)>) {
        return entries;
    }
    function setAndRead(k: word, value: word) returns (word) {
        entries[k] = value;
        return entries[k];
    }
}
