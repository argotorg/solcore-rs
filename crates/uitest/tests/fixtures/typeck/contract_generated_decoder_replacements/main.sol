pragma solcore;
enum Proxy<t> {
    Proxy
}
enum memory<t> {
    memory(word)
}
enum bytes {}
enum MemoryWordReader {}
function abi_decode(s: memory<bytes>, p: Proxy<word>, r: Proxy<MemoryWordReader>) returns (word) {
    return 9;
}
contract C {
    constructor(x: word) {}
    function main() {}
}
