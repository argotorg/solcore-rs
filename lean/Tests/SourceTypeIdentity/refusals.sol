pragma solcore;
import {uint8} from std.unsigned;
import * as S from std;
import {Proxy as Private} from hidden;
enum string { Local(bool) }
enum Proxy<t> { Proxy(word) }

trait Coerce<From, To> { function coerce(x: From) returns (To); }
impl Coerce<S.Proxy<word>, S.Proxy<bool>> {
    function coerce(x: S.Proxy<word>) returns (S.Proxy<bool>) { return @bool; }
}

function privateFixed(w: word) returns (uint8) { return uint8(w); }
function wordIsDistinct(x: uint8) returns (word) { return x; }
function otherText(x: string) returns (S.string) { return x; }
function wrongInner() returns (S.Proxy<bool>) { return @word; }
function payload() returns (Proxy<word>) { return @word; }
function privateProxy() returns (Private<word>) { return @word; }
