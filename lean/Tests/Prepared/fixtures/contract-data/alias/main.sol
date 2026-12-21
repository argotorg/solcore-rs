pragma solcore;
contract C<t> {
    enum Box { Box(word) }
    type Alias = Box;
    x: (word, Alias);
    function main() {}
}
