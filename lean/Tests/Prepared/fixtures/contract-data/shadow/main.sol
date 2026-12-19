pragma solcore;
import * from std;
enum Key { G(word) }
contract C<t> {
    enum Key { K(word) }
    type Alias = Key;
    xs: mapping(Alias => word);
    function main() {}
}
