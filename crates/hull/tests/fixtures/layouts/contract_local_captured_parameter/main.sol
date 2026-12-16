pragma solcore;

//~ layout: unlowerable
contract C<t> {
    enum Holder<a> {
        Hold(t)
    }
    enum Chain {
        End,
        Next(Holder<Chain>)
    }

    function use(x: Chain) {
        assembly {
            sstore(0, 1)
        }
    }

    function main() {
        use(Chain.End);
    }
}
