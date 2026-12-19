pragma solcore;
import * from std;

struct Cell { length: word; }

impl LVA<Cell, word> {
    function acc(c: Cell) returns (word) { return c.length; }
}
impl RVA<Cell, word> {
    function acc(c: Cell) returns (word) { return c.length; }
}

function given<t>(p: Proxy<t>) returns (word) { return 1; }

function members(x: word) returns (word) {
    let c = Cell(x);
    let f: StructField<Cell, word> = StructField(c);
    let p: MemberAccessProxy<Cell, bool, word, word> = MemberAccessProxy(c, true);
    match (f) {
        case StructField(first) {
            match (p) {
                case MemberAccessProxy(second, _) {
                    return LVA.acc(first) + RVA.acc(second) + given(@word);
                }
            }
        }
    }
}
