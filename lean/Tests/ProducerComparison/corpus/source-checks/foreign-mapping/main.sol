pragma solcore;
import { RValueIdxAccess } from std;
enum mapping<k, v> { Mk(word) }
type Table = mapping(word => word);
impl RValueIdxAccess<(Table, word), word> {
    function lookup(p: (Table, word)) returns (word) { return 0; }
}
function get(m: Table, k: word) returns (word) { return m[k]; }
