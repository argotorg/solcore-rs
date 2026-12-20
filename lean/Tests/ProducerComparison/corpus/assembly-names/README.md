Four cases read contracts of [`tests/e2e`](../../../../../tests/e2e) in place.
`control-flow-local-lifetimes` here is that directory's contract with a Yul function
named `x`, like a variable of the block. The free-function witnesses exercise lexical
binding independently of contract publication.

`source-local` and `source-local-std` use the same body with source-level
addition. The latter imports std's operator implementation. The `sourceLocal`
entry in `shadowing` reads the same two bindings and adds them in assembly.
