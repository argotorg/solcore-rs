The assignment, comptime, Yul and repeated-pattern inputs preserve the source from
solcore-rs's definite-assignment tests. The diagnostic fixture lists half-open UTF-8
byte ranges, followed by the original binding's range when an error names it.
`cases.json` compares the examples from the definite-assignment rule with the pinned
compiler. `upstream` identifies a separate header or inference refusal that can
precede publication of an otherwise checked form.
The `pin` ranges are the pinned compiler's frontend errors for the same input.
The full-source execution cases read unit and fieldless constructors from declarations
with no written initializer. The capture case records the value read in the copied
environment alongside the whole-function evaluator's lambda refusal. Alias cases keep
the SAIL writer's reason when it omits the body.

Assembly controls, binding lists, shared variable/function names and word literals
are checked at their written spans. The separate assembly execution corpus exercises
same-kind hiding and the original upstream contracts.
