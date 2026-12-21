pragma solcore;
import * from std;
import * from std.dispatch;
import * from std.Generic;
import * from std.ABIGeneric;

enum One {
    One(())
}
impl MethodFields<One> {
    function methodFields(p: Proxy<One>) returns (string) {
        return "custom";
    }
}
