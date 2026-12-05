pragma solcore;
import * from std;
import * from std.dispatch;
contract C {
    constructor() { let x: comptime<word>; }
    fallback() { let y: comptime<()>; }
}
