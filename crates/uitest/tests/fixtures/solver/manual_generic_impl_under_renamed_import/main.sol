pragma solcore;

import { Generic as G } from std.Generic;

enum Box {
    Box(word)
}

impl G<Box, word> {
    function from(x: Box) returns (word) {
        return 7;
    }
    function to(x: word) returns (Box) {
        return Box(x);
    }
}
