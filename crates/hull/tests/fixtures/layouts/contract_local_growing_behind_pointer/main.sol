pragma solcore;

//~ layout: finite
// The argument grows behind `Ptr`, which does not store it.
contract C<t> {
    enum Ptr<p> {
        Ptr(word)
    }
    enum A<u> {
        End,
        Next(u, Ptr<A<(u, word)>>)
    }
    function use(x: A<word>) {
        assembly {
            sstore(0, 1)
        }
    }
    function main() {
        use(A.Next(1, Ptr.Ptr(0)));
    }
}
