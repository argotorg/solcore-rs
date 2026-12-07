pragma solcore;

enum Box<a> { Wrap(a) }

trait Keep<t> {
    function keep(x: t) returns (t);
}

impl Keep<word> {
    function keep(x: word) returns (word) { return x; }
}

function chosen<t>(x: t) returns (t) where t: Keep {
    return Keep.keep(x);
}

function identity<t>(x: t) returns (t) { return x; }
