pragma solcore;
function captured() returns (()) {
    let u: ();
    let get: function(word) returns(()) = lam (ignored: word) -> () { return u; };
    return get(1);
}
