pragma solcore;
import * from std;
contract Bad {
    entries: mapping(word => word);
    function bad() { entries = entries; }
}
