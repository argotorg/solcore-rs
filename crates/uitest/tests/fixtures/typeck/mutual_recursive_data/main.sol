pragma solcore;

enum A {
    Nil,
    A(B)
}
enum B {
    B(A)
}

enum D {
    D(C)
}
enum C {
    Nil,
    C(D)
}

enum P {
    P(Q)
}
enum Q {
    Q(word, R)
}
enum R {
    Nil,
    R(P)
}

function f(x: A) returns (word) {
    return 0;
}
