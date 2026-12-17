# Elastic buffer from generated RTL

Run `bash examples/slot/check.sh` from the repository root with the pinned
Lean toolchain, Python and Yosys 0.52. The script translates
[slot.sv](../../solvers/slot.sv), checks the generated manifest's port
names, IDs, widths and clock, combines the emitted model with
[Proof.lean.txt](Proof.lean.txt), then asks Lean to check the combined file.
The RTL is read unchanged. Inspect `build/SlotChecked.lean` and
`build/Slot.json` after the run.

The specification represents the buffer as an optional bit. Outputs
describe the state just before the active clock edge. A synchronous
reset clears the slot and cancels transfers on that edge. Otherwise
the consumer can remove the old payload and the sender can insert a
new one on the same edge. The exposed payload while invalid has no
queue meaning.

| Statement | Scope |
|---|---|
| `bridge` | Reduces the generated compiled outputs and register updates to explicit one-bit equations using verified compiler correctness and definitional equality |
| `cycle` | Checks queue behavior and register effects for every possible input and register valuation |
| `refines`, `safety` | Uses the generic temporal library to lift local correctness to every infinite trace, starting with arbitrary register state |
| `resetClears` | A reset edge clears occupancy and the payload register |
| `noLossWhileStalled` | A valid payload remains visible and stored, and ready is low, when reset and take are both low |
| `response` | Every accepted payload is delivered on the first subsequent take if take recurs and reset stays low after acceptance |

The response premise permits unbounded stalls and arbitrary later send/data
inputs. Reset can discard an item. A consumer can also withhold take
forever. The liveness theorem deliberately exposes these environmental
dependencies. Safety does not require either premise. A register may be
full initially, so the pre-reset prefix can deliver its initial payload.

This is a handwritten specification and proof for an automatically emitted
two-state netlist. The source frontend and Yosys transformations are trusted
for this result. The manifest check guards against changed interface mappings
and cannot establish synthesis equivalence. The separate solver runs give
additional evidence with their own assumptions and trust boundaries.
