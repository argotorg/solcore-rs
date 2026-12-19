pragma solcore;
import * from std;
import * from std.dispatch;
import { sload, sstore } from std.opcodes;
enum Wide { Wide(word, word) }
impl StorageSize<Wide> {
    function size(p:Proxy<Wide>) returns (word) { return 2; }
}
impl CanStore<storage<Wide>, Wide> {
    function load(p:storage<Wide>) returns (Wide) {
        let base:word = Typedef.rep(p);
        return Wide(sload(base), sload(primAddWord(base, 1)));
    }
    function store(p:storage<Wide>, x:Wide) {
        let base:word = Typedef.rep(p);
        match (x) {
            case Wide(l, r) { sstore(base, l); sstore(primAddWord(base, 1), r); }
        }
    }
}
contract Layout {
    wide:Wide;
    tail:word;
}
