pragma solcore;
export { Chain(*) };
enum Box<t> {
    B(t)
}
enum Chain<t> {
    End(word),
    Link(word, Chain<Box<t>>)
}
