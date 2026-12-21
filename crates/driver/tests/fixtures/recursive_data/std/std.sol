pragma solcore;
export { Chain(*) };
enum Chain {
    End(word),
    Link(word, Chain)
}
