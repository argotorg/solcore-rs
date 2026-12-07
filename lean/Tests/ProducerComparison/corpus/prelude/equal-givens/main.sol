pragma solcore;
import {uint256, Proxy, string} from std;
import * from std.dispatch;

function one(p:(word,word)) returns(word) { return 0; }
function two(x:word,y:word) returns(word) { return x; }
function use<F,G>(f:F,g:G) returns(word)
  where F:invokable<(word,word),word>, G:invokable<(word,word),word> { return g(41,9); }
function observed() returns(word) { return use(one,two); }

contract Witness {
    // #[() -> 41]
    function example() public returns(uint256) { return uint256(observed()); }
}
