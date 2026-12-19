pragma solcore;

enum Ptr<t> {
    Ptr(word)
}
enum Tree<a> {
    Leaf,
    Node(Ptr<Tree<a>>, a, Ptr<Tree<a>>)
}
