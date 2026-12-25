pragma solcore;

// An interface function is an external entry point: it has a fixed signature.
interface IToken {
    function IToken() returns (bool);
    function generic<t>(x: t) returns (bool);
    function fixed(comptime x: word) returns (bool);
}
