The contracts from `tests/e2e` retain their execution directives. The corrected
control-flow input renames the conflicting Yul function. The free-function
witnesses exercise lexical binding independently of contract publication.

`source-local` and `source-local-std` use the same body with source-level
addition. The latter imports std's operator implementation. The `sourceLocal`
entry in `shadowing` reads the same two bindings and adds them in assembly.
