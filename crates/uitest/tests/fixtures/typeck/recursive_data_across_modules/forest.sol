pragma solcore;

import { Tree } from main;
export { Forest };

enum Forest {
    Empty,
    Trees(Tree)
}
