pragma solcore;

//~ layout: refused
contract C<t> {
    enum Holder<a> {
        Hold(a)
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
