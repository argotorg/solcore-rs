pragma solcore;
import * from std;
type M = mapping(word => word);
function inferred(a: M, n: M) { let m = a; m = n; }
function onPost(a: M, n: M, c: bool) { let m = a; for (;c;m = n) { break; } }
function rebind(a: storage<M>, n: storage<M>) { let reference = a; reference = n; }
