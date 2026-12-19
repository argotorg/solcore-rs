pragma solcore;
import * from std;
import * from std.dispatch;
enum Name {}
impl SigString<Name> {
    function sigStr(p: Proxy<Name>) returns (string) {
        return "f";
    }
}

// #[deploy(0x) -> success]
// #[raw(0xd436297800000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "manual-canonical") -> success(0x)]
// #[raw(0x13d1aa2e00000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000009, label = "manual-flat") -> success(0x0000000000000000000000000000000000000000000000000000000000000007)]
contract C {
    function f(x: (uint256, uint256)) returns (uint256) {
        return 7;
    }
    function main() {
        let m = Method(@Name, @NonPayable, @(uint256, uint256), @uint256, f);
        RunDispatch.go(m);
    }
}
