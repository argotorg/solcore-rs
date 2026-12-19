pragma solcore;

type Pair(a) = (a, a);

// A field whose aliases do not expand is an error, never a field that stores
// nothing: here one misses an alias argument, and one exhausts the expansion
// budget before the field that holds `Wide` itself.
enum Short {
    Short(Pair)
}

enum Wide {
    End,
    Next(Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<Pair<word>>>>>>>>>>>>>, Wide)
}
function entry() returns (word) { return 1; }
