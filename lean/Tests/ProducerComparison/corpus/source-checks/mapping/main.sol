pragma solcore;
import * from std;
type M = mapping(word => word);
function whole(m: M, n: M) { m = n; }
function nested(m: mapping(word => M), n: M, i: word) { m[i] = n; }
function member(m: M, i: word, v: word) { m[i] = v; }
