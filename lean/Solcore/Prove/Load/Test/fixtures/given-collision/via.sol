pragma solcore;
trait Marker<t> { function mark(x: t) returns (word); }
impl Marker<function(word,word) returns (word)> {
    function mark(x: function(word,word) returns (word)) returns (word) { return 22; }
}
impl Marker<function((word,word)) returns (word)> {
    function mark(x: function((word,word)) returns (word)) returns (word) { return 11; }
}
function one(x: (word,word)) returns (word) { return 1; }
function two(x: word, y: word) returns (word) { return 2; }
function direct1() returns (word) { return Marker.mark(one); }
function direct2() returns (word) { return Marker.mark(two); }
function pick<a,b>(z: a, x: b) returns (word)
    where a: Marker, b: Marker {
    return Marker.mark(x);
}
function selected() returns (word) { return pick(two,one); }
contract Test {
    function main() returns (word) { return selected(); }
}
