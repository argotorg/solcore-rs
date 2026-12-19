pragma solcore;

import { storage, uint256, CanStore, StorageSize } from std;
import { Generic } from std.Generic;
import { StorageDeriving } from std.StorageGeneric;

export { Pair(*) };

// The existing storage-deriving imports also derive the write capability.
struct Pair {
    first: uint256;
    second: uint256;
}
