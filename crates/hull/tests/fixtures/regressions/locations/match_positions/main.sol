pragma solcore;

import * from std;
import * from std.dispatch;

contract MatchPositions {
    enum Opt {
        None,
        Some(uint256)
    }

    enum Color {
        Red,
        Green,
        Blue
    }

    enum Two {
        Two(Opt, Opt)
    }

    enum Words {
        Words(uint256, uint256)
    }

    function pick(n: uint256) returns (Opt) {
        if (n == uint256(0)) {
            return Opt.None;
        }
        return Opt.Some(n);
    }

    function shade(n: uint256) returns (Color) {
        if (n == uint256(0)) {
            return Color.Red;
        }
        if (n == uint256(1)) {
            return Color.Green;
        }
        return Color.Blue;
    }

    function payload(n: uint256) public returns (uint256) {
        let o = pick(n);
        match (o) {
            case Opt.None {
                return uint256(1);
            }
            case Opt.Some(x) {
                return x + uint256(2);
            }
        }
    }

    function exits(n: uint256) public returns (uint256) {
        let o = pick(n);
        let r = uint256(0);
        match (o) {
            case Opt.None {
                r = r + uint256(1);
            }
            case Opt.Some(x) {
                r = r + x;
            }
        }
        return r;
    }

    function three(n: uint256) public returns (uint256) {
        let c = shade(n);
        match (c) {
            case Color.Red {
                return uint256(10);
            }
            case Color.Green {
                return uint256(20);
            }
            case Color.Blue {
                return uint256(30);
            }
        }
    }

    function wild(n: uint256) public returns (uint256) {
        let c = shade(n);
        match (c) {
            case Color.Red {
                return uint256(1);
            }
            case _ {
                return uint256(2);
            }
        }
    }

    function pair(n: uint256, m: uint256) public returns (uint256) {
        let o = pick(n);
        let c = shade(m);
        match (o, c) {
            case (Opt.Some(x), Color.Blue) {
                return x;
            }
            case (_, Color.Red) {
                return uint256(3);
            }
            case (_, _) {
                return uint256(4);
            }
        }
    }

    function nested(n: uint256, m: uint256) public returns (uint256) {
        let o = pick(n);
        let c = shade(m);
        match (o) {
            case Opt.Some(x) {
                match (c) {
                    case Color.Red {
                        return x;
                    }
                    case _ {
                        return uint256(5);
                    }
                }
            }
            case Opt.None {
                return uint256(6);
            }
        }
    }

    function call(n: uint256) public returns (uint256) {
        match (pick(n)) {
            case Opt.None {
                return uint256(7);
            }
            case Opt.Some(x) {
                return x;
            }
        }
    }

    function word_cases(n: uint256) public returns (uint256) {
        let w: word = Typedef.rep(n);
        match (w) {
            case 0 {
                return uint256(8);
            }
            case 7 {
                return uint256(9);
            }
            case _ {
                return uint256(10);
            }
        }
    }
    // The first arm leaves the column that is tested first unconstrained, and a
    // later arm names each constructor.
    function lead(n: uint256, m: uint256) public returns (uint256) {
        let c = shade(n);
        let o = pick(m);
        match (c, o) {
            case (_, Opt.Some(x)) {
                return x;
            }
            case (Color.Red, _) {
                return uint256(1);
            }
            case (Color.Green, _) {
                return uint256(2);
            }
            case (Color.Blue, _) {
                return uint256(3);
            }
        }
    }

    // The same with literals.
    function lead_words(n: uint256, m: uint256) public returns (uint256) {
        let w: word = Typedef.rep(n);
        let o = pick(m);
        match (w, o) {
            case (_, Opt.Some(x)) {
                return x;
            }
            case (0, _) {
                return uint256(1);
            }
            case (1, _) {
                return uint256(2);
            }
            case (_, _) {
                return uint256(3);
            }
        }
    }

    // A trailing wildcard serves the constructors that no arm names.
    function trailing(n: uint256) public returns (uint256) {
        let c = shade(n);
        match (c) {
            case Color.Blue {
                return uint256(1);
            }
            case _ {
                return uint256(2);
            }
        }
    }

    // Two variables of a type that is not a word.
    function two_vars(n: uint256, m: uint256) public returns (uint256) {
        let t = Two.Two(pick(n), pick(m));
        match (t) {
            case Two.Two(x, y) {
                return uint256(11);
            }
        }
    }
    // A variable arm binds the whole value.
    function whole(n: uint256) public returns (uint256) {
        let c = shade(n);
        match (c) {
            case Color.Red {
                return uint256(1);
            }
            case other {
                return uint256(2);
            }
        }
    }

    // Patterns inside patterns, a test to the right of a variable.
    function inside(n: uint256, m: uint256) public returns (uint256) {
        let t = Two.Two(pick(n), pick(m));
        match (t) {
            case Two.Two(Opt.Some(x), Opt.None) {
                return x;
            }
            case Two.Two(_, _) {
                return uint256(12);
            }
        }
    }

    // An arm that follows an arm that matches everything is never reached, so it
    // names no constructor: `Color.Blue` is tested at the wildcard that serves it.
    function dead(n: uint256) public returns (uint256) {
        let c = shade(n);
        match (c) {
            case Color.Red {
                return uint256(1);
            }
            case _ {
                return uint256(2);
            }
            case Color.Blue {
                return uint256(3);
            }
        }
    }

    // The same with literals.
    function dead_words(n: uint256) public returns (uint256) {
        let w: word = Typedef.rep(n);
        match (w) {
            case 0 {
                return uint256(1);
            }
            case _ {
                return uint256(2);
            }
            case 7 {
                return uint256(3);
            }
        }
    }

    // Two variables that the arm uses, so that each is bound at run time.
    function both(n: uint256, m: uint256) public returns (uint256) {
        let w = Words.Words(n, m);
        match (w) {
            case Words.Words(x, y) {
                return x + y;
            }
        }
    }

    // The column of the option is tested before the column of the word, so the
    // variables of the first arm are bound in another order than they are written.
    function reversed(n: uint256, m: uint256) public returns (uint256) {
        let o = pick(m);
        match (n, o) {
            case (x, Opt.Some(y)) {
                return x + y;
            }
            case (x, Opt.None) {
                return x;
            }
        }
    }
}
