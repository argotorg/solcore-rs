pragma solcore;

//~ layout: refused
// `P` stores its own `a`, so `A` holds an `A` with a growing argument.
contract C<t> {
    enum P<a> {
        K(a)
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
