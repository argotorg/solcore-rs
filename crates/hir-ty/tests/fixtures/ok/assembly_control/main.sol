pragma solcore;

function localControl(n: word, run: bool, stopEarly: bool) returns (word) {
    let x: word;
    while (run) {
        run = false;
        assembly {
            for {
                let i := n
            } i {
                i := sub(i, 1)
            } {
                {
                    if i {
                        switch i
                        case 1 {
                            continue
                        }
                        default {
                            break
                        }
                    }
                }
                break
            }
        }
        if (stopEarly) {
            break;
        }
        continue;
    }
    assembly {
        function choose(v) -> result {
            result := v
            for {
                if iszero(v) {
                    leave
                }
            } v {
                leave
            } {
                switch v
                case 1 {
                    {
                        if v {
                            leave
                        }
                    }
                }
                default {
                    break
                }
            }
        }
        x := choose(n)
    }
    return x;
}
