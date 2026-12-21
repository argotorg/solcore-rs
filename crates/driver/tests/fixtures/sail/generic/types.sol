pragma solcore;
import * from std.Generic;
export { Choice(*), Plain(*), Rep };

enum Choice<a> {
    Empty,
    One((a, word)),
    Many(a, word, bool)
}
enum Void {}
enum Plain {
    Plain(word)
}
pragma no-generic-instance-for Plain;
type Rep(a) = sum<(), sum<(a, word), (a, (word, bool))>>;

// Independent source definitions of the two expected match trees.
function referenceFrom<a>(x: Choice<a>) returns (Rep<a>) {
    match (x) {
        case Choice.Empty {
            return inl(());
        }
        case Choice.One(f0) {
            return inr(inl(f0));
        }
        case Choice.Many(f1, f2, f3) {
            return inr(inr((f1, (f2, f3))));
        }
    }
}
function referenceTo<a>(x: Rep<a>) returns (Choice<a>) {
    match (x) {
        case inl(()) {
            return Choice.Empty;
        }
        case inr(inl(f0)) {
            return Choice.One(f0);
        }
        case inr(inr((f1, (f2, f3)))) {
            return Choice.Many(f1, f2, f3);
        }
    }
}
