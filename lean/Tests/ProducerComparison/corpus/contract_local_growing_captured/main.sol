pragma solcore;

//~ layout: unlowerable
// `P` stores the contract's `t`, not its own `a`, so `A`'s argument grows only
// at a position that is not stored: the layout descent ends at `t`, which has
// no runtime representation.
contract C<t> {
    enum P<a> {
        K(t)
    }
    enum A<u> {
        End,
        Next(P<A<(t, word)>>)
    }
    function use(x: A<word>) {
        assembly {
            sstore(0, 1)
        }
    }
    function main() {
        use(A.End);
    }
}
