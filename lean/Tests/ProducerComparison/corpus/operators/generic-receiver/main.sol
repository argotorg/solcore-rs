pragma solcore;
import * from std;
function givenIndex<c,i,v>(x:c,k:i) returns(v) where(c,i): RValueIdxAccess<v> { return x[k]; }
