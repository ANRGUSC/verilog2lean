# Unbounded safety, composition and fair progress

[Temporal.lean](../Verilog2Lean/Temporal.lean) uses labelled transition systems.
Choose a state type, an initial predicate, an event alphabet, and a transition
relation. An edge labelled `none` may update private state. The separate
`System.move` relation also permits a silent pause that preserves the entire
state. Visible labels always require an actual transition. Model inputs as
part of a visible label when their timing or value must be preserved.

| Checked theorem | Obligation supplied by a design | Conclusion |
|---|---|---|
| `Run.always` | Initial and one-step invariant | Property holds at every clock, including stalls |
| `Refinement.path` | Inductive source predicate and simulation for each enabled step | The abstract finite path has the same ordered list of visible events |
| `Refinement.run` | The same simulation and a concrete run | The abstract run has the identical infinite stream of event options |
| `Refinement.lift` | Simulation and abstract invariant | The concrete invariant includes the abstract property under the state projection |
| `Refinement.trans` | Two simulations | A composed projection and a conjunction of their invariant obligations |
| `Refinement.parallel` | Simulations over a shared alphabet | A refinement of the synchronized product |
| `eventuallyOfRank` | Initial pending state, recurring external pulses, local progress rule | A response occurs at some finite future clock |

Parallel composition requires both components to agree on every visible
event. On silent steps a component may advance privately or pause.
This rule does not show that two independently connected interfaces
cannot deadlock. A refinement can have an infinite silent execution.
Liveness therefore requires a separate proof.

## Ranking argument

`Recurs pulse` means that every suffix of the infinite input stream contains
a pulse. On each pending step the system must respond, or preserve the
pending obligation without increasing a natural-valued rank. A pulse on
a non-response step must strictly decrease it. The proof constructs a
response or a position after another strict decrease. More decreases
than the initial rank would contradict nonnegativity. There is no finite
clock cutoff, SAT oracle or assumed upper bound on the gap between pulses.

## Parameterized service example

`Handshake.tick` accepts a request only when empty. After acceptance
it consumes a configurable number of grants and delivers on the next
grant. Additional requests during service are ignored. The state starts
empty and the inputs are arbitrary streams of requests and grants.

* `Handshake.simulates` projects to a one-place abstract queue, hiding the countdown.
* `Handshake.queueSafety` proves trace inclusion for every payload type, delay and input stream.
* `Handshake.response` proves that each accepted payload is eventually delivered if grants recur. It places no constraint on later request payloads.

This example is a Lean transition system. Its policy precludes a new
acceptance on the same cycle as a delivery. The generated elastic
buffer example in [examples/slot](../examples/slot) uses a separate
specification supporting simultaneous transfers and synchronous reset.

Run `lake build Verilog2Lean.Temporal` to check the library.
