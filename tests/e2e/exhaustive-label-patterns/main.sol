pragma solcore;

// A match is exhaustive when its arms, labels evaluated, cover the
// scrutinee's type: `case 0` and `case 1` at `Bit`, whose `fromInteger` gives
// `Bit.Zero` and `Bit.One`, need no default, under a constructor and in a
// tuple as well. Each match runs at each constructor.
import * from std;
import * from std.dispatch;

enum Bit {
    Zero,
    One
}

enum Maybe {
    Nothing,
    Just(Bit)
}

impl Int<Bit> {
    function fromInteger(x: integer) returns (Bit) {
        match (x) {
            case 0 {
                return Bit.Zero;
            }
            case _ {
                return Bit.One;
            }
        }
    }
}

function toBit(w: word) returns (Bit) {
    match (w) {
        case 0 {
            return Bit.Zero;
        }
        case _ {
            return Bit.One;
        }
    }
}

function bitLabel(b: Bit) returns (uint256) {
    match (b) {
        case 0 {
            return 10;
        }
        case 1 {
            return 11;
        }
    }
}

function maybeLabel(m: Maybe) returns (uint256) {
    match (m) {
        case Maybe.Nothing {
            return 0;
        }
        case Maybe.Just(0) {
            return 1;
        }
        case Maybe.Just(1) {
            return 2;
        }
    }
}

function pairLabel(b: Bit, flag: bool) returns (uint256) {
    match (b, flag) {
        case (0, _) {
            return 1;
        }
        case (1, true) {
            return 2;
        }
        case (1, false) {
            return 3;
        }
    }
}

// #[scenario("exhaustive_label_patterns")]
// constructor()
// #[deploy(0x) -> success]
// #[raw(0x3197a9f50000000000000000000000000000000000000000000000000000000000000000, label = "bit(0) is Bit.Zero") -> success(0x000000000000000000000000000000000000000000000000000000000000000a)]
// #[raw(0x3197a9f50000000000000000000000000000000000000000000000000000000000000001, label = "bit(1) is Bit.One") -> success(0x000000000000000000000000000000000000000000000000000000000000000b)]
// #[raw(0x3197a9f50000000000000000000000000000000000000000000000000000000000000005, label = "bit(5) is Bit.One") -> success(0x000000000000000000000000000000000000000000000000000000000000000b)]
// #[raw(0xfc9ffabf0000000000000000000000000000000000000000000000000000000000000000, label = "maybe(0) is Nothing") -> success(0x0000000000000000000000000000000000000000000000000000000000000000)]
// #[raw(0xfc9ffabf0000000000000000000000000000000000000000000000000000000000000001, label = "maybe(1) is Just(Bit.Zero)") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xfc9ffabf0000000000000000000000000000000000000000000000000000000000000002, label = "maybe(2) is Just(Bit.One)") -> success(0x0000000000000000000000000000000000000000000000000000000000000002)]
// #[raw(0xedaceefe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, label = "pair(0, false) is (Bit.Zero, _)") -> success(0x0000000000000000000000000000000000000000000000000000000000000001)]
// #[raw(0xedaceefe00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001, label = "pair(1, true) is (Bit.One, true)") -> success(0x0000000000000000000000000000000000000000000000000000000000000002)]
// #[raw(0xedaceefe00000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000, label = "pair(1, false) is (Bit.One, false)") -> success(0x0000000000000000000000000000000000000000000000000000000000000003)]
contract ExhaustiveLabelPatterns {
    function bit(x: uint256) public returns (uint256) {
        match (x) {
            case uint256(w) {
                return bitLabel(toBit(w));
            }
        }
    }

    function maybe(x: uint256) public returns (uint256) {
        match (x) {
            case uint256(w) {
                match (w) {
                    case 0 {
                        return maybeLabel(Maybe.Nothing);
                    }
                    case _ {
                        return maybeLabel(Maybe.Just(toBit(w - 1)));
                    }
                }
            }
        }
    }

    function pair(x: uint256, flag: bool) public returns (uint256) {
        match (x) {
            case uint256(w) {
                return pairLabel(toBit(w), flag);
            }
        }
    }
}
