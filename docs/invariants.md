# Automatic invariants and assertion proofs

```sh
python3 -m verilog2lean examples/arbiter.sv --top arbiter --auto --out build/Arbiter.lean
python3 -m verilog2lean.invariants build/Arbiter.lean --out build/ArbiterProof.lean
```

For the [arbiter](../examples/arbiter.sv) this prints

```text
claim_1: reset sets grant = 0, phase = 0, age = 0 [rst_n = 0 at any sample]
claim_2: grant is zero or one-hot [rst_n = 0 at the first sample]
claim_3: phase <= 2 [rst_n = 0 at the first sample]
claim_4: age <= 9 [rst_n = 0 at the first sample]
claim_5: (grant, phase) in {(0, 0), (1, 1), (2, 1), (4, 1), (0, 2)} [rst_n = 0 at the first sample]
claim_6: assert:bounded from age <= 9 [rst_n = 0 at the first sample]
...
```

Nobody supplies an invariant. Each claim is a Lean theorem about the compiled
model for every initial state, every input stream and every cycle after one
sample that satisfies the premise in brackets. The reset claim covers a single
edge from any state and registers of any width.

## How a claim is found

The search takes a register or a small group of registers with at most eight
bits together. It collects the logic behind their next values and splits it
into at most 16 free bits. Logic that does not fit is cut, and the cut wire
becomes free. A free wire can take any value, so a cut can lose a true
invariant and cannot admit a false one. Exact reachability from the reset
values then yields the set of values that the group can ever hold.

A register without a reset uses its declared initial value. The theorem then
has the premise that the initial state satisfies the invariant.

## How Lean checks it

[Sweep.lean](../Verilog2Lean/Sweep.lean) evaluates the logic on all
assignments of the free bits at once. A wire bit is a natural number with one
bit for each assignment, 65,536 for 16 free bits. AND, OR and XOR of these
numbers evaluate a gate on all assignments in one step. Lean's kernel computes
such operations on literals directly, so `decide +kernel` finishes in a
fraction of a second for a typical claim.

| Theorem | Statement |
| --- | --- |
| `sweep_sound` | For every expression and width, each column has the value of the expression at each assignment. |
| `pattern_testBit`, `row_testBit` | The columns of the free bits enumerate every assignment, and each real state and input is one of them. |
| `run_fixed` | In an ordered gate list each wire equals its expression over the final wires. |
| `grow_fits`, `bank_fits` | The table describes the real wires, next state and outputs, whichever wires were cut. |
| `always_after`, `always_from` | A checked certificate gives the invariant at every cycle. |
| `goal_after`, `goal_from` | It gives the assertion at every cycle. |
| `once` | One edge with the start inputs establishes the condition from any state. |

The theorems use only `propext`, `Classical.choice` and `Quot.sound`. The
search in Python is untrusted. A wrong set of values fails in the kernel, and a
[test](../tests/test_invariants.py) confirms this. Three further tests inject a
fault into the arbiter and require the matching assertion to stay open.

## Limits

* Multiplication, division and shifts by a variable amount are cut.
* Registers wider than eight bits take part in reset claims. Otherwise they are only free wires.
* An assertion listed as `open` is not proved. It can be false or beyond the search.
* An invariant describes what the design does. It need not be what the designer intended.
* The import from RTL to the circuit stays trusted, as [described here](translation.md).
