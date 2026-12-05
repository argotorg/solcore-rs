pragma solcore;
// A closed storage vocabulary for exercising constructor scope and field offsets.
pragma no-patterson-condition;
pragma no-coverage-condition;
export { Proxy(*), storage(*), StorageSize, CanStore, Assign };

enum Proxy<t> { Proxy }
enum storage<t> { storage(word) }

trait StorageSize<t> { function size(x: Proxy<t>) returns (word); }
impl StorageSize<()> { function size(x: Proxy<()>) returns (word) { return 0; } }
impl StorageSize<word> { function size(x: Proxy<word>) returns (word) { return 1; } }
impl<a, b> StorageSize<(a, b)> where a: StorageSize, b: StorageSize {
    function size(x: Proxy<(a, b)>) returns (word) {
        let left: word = StorageSize.size(@a);
        let right: word = StorageSize.size(@b);
        let size: word;
        assembly { size := add(left, right) }
        return size;
    }
}

trait CanStore<p, t> {
    function load(ref: p) returns (t);
    function store(ref: p, value: t) returns (());
}
trait Assign<p, t> { function assign(ref: p, value: t) returns (()); }
impl<p, t> Assign<p, t> where p: CanStore<t> {
    function assign(ref: p, value: t) returns (()) { CanStore.store(ref, value); }
}
impl CanStore<storage<word>, word> {
    function load(ref: storage<word>) returns (word) {
        match (ref) { case .storage(slot) {
            let v: word;
            assembly { v := sload(slot) }
            return v;
        } }
    }
    function store(ref: storage<word>, value: word) returns (()) {
        match (ref) { case .storage(slot) { assembly { sstore(slot, value) } } }
    }
}
