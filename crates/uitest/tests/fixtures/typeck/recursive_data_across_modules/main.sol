pragma solcore;

import { Forest } from forest;
export { Tree };

enum Tree {
    Leaf,
    Node(word, Forest)
}
