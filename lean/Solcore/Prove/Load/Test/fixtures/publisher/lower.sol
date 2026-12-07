pragma solcore;
contract Shell { supply: word; }
function supplyRef() returns (word) { return 0; }
function deployShell() {}
function mint(x: word) returns (word) { return x; }
function run() returns (word) { return 1; }
function defaultFallback() returns (word) { return 0; }
function callbacks() {
    let m = mint;
    let r = run;
    let f = defaultFallback;
}
