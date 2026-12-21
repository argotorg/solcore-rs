pragma solcore;

// An alias declared in a generic contract expands as written, so a data type
// that holds itself through one contains itself.
contract C<t> {
    type Same = Chain;
    type Id(a) = a;

    enum Chain {
        End,
        Next(Same)
    }

    enum Tree {
        Leaf,
        Node(Id<Tree>)
    }

    function main() {}
}
