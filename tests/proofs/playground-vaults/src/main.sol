pragma solcore;

// The contracts the tests load. Vaults.sol and engine.sol are byte-for-byte copies of
// playground/src/examples/composition/'s: three vaults over one settlement engine, with a direct
// caller or a signer recovered by ecrecover, and a flat, a basis-point or a stacked fee.

import Vaults;
