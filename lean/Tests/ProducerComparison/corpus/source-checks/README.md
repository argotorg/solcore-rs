The assignment, comptime, Yul and repeated-pattern inputs preserve the source from
the Rust compiler's definite-assignment tests. The diagnostic fixture lists half-open
UTF-8 byte ranges, followed by the original binding's range when an error names it.
`cases.json` compares the examples from the definite-assignment rule with the Rust
compiler. `refusals` identifies a separate header or inference refusal that can
precede publication of an otherwise checked form.
The `compiler` ranges are the Rust compiler's frontend errors for the same input.
The full-source execution cases read unit and fieldless constructors from declarations
with no written initializer. The capture case returns the value read in the copied
environment, in both producers. Alias cases keep
the SAIL writer's reason when it omits the body.

Assembly controls, binding lists, shared variable/function names and word literals
are checked at their written spans. The separate assembly execution corpus exercises
same-kind hiding and the original e2e contracts.
