# Automatic proofs about every cycle

```sh
python3 -m verilog2lean examples/fifo.sv --top fifo --auto --out build/Fifo.lean
python3 -m verilog2lean.invariants build/Fifo.lean --out build/FifoProof.lean
```

For a small [FIFO](../examples/fifo.sv) this prints, among others,

```text
Premise: rst = 1 at the first sample
  behaviour_0: count <= 8
  behaviour_1: count[2:0] = wptr - rptr
  behaviour_fact_0: full <-> count = 8
  behaviour_fact_10: rst = 0 -> count' = (count + put) - take
  behaviour_fact_13: rst = 0 and put -> wptr' = wptr + 1
  behaviour_fact_14: dout = mem[rptr]
  behaviour_fact_15: rst = 0 and put -> mem'[wptr] = din
  behaviour_fact_16: rst = 0 and put = 0 -> mem' = mem
  behaviour_queue_0_order: mem is a queue: din enters if put, dout leaves if take, in order,
    with count words inside (while rst = 0)
Premise: rst = 1 at any sample
  reset_after: reset sets count = 0, rptr = 0, wptr = 0
```

Nobody supplies these facts. Each line is a Lean theorem about the compiled
model for every initial state, every input stream and every cycle after one
that meets the premise. A primed name is the value one cycle later.

There are five kinds:

* **Invariants** restrict the registers at every cycle: ranges, equalities,
  sums and differences, one-hot codes, and implications between conditions.
* **Sample facts** say how outputs and named wires follow from registers and inputs.
* **Transitions** say what a register, memory or output does in the next cycle.
* **Queues** deliver their words in order, for any number of cycles.
* **Assertions** of the source, if the model exposes them. A false one comes with
  [a run on which it fails](#false-assertions).

`assume` statements of the source become premises that must hold at every
cycle. The report then names the length of a random run that meets them all. If
no run meets them, the tool claims nothing, because every claim would be empty.

## Queues

A FIFO must not lose, repeat or reorder words. No statement about one or
two cycles says that. The tool looks for a buffer and for the place of its first word.
[queues.py](../verilog2lean/queues.py) knows these layouts, with cells in a memory, in
numbered registers or in one wide register:

* rings, with two positions, a position and a count, positions with a wrap bit, or one-hot positions,
* lines, whose words move up: shift registers, skid buffers and register slices,
* buffers with an extra output register, and queues that pass a word through while they are empty.

It then proves a few laws about each cycle, such as "each cell keeps its
word unless one enters there". [Queue.lean](../Verilog2Lean/Queue.lean) derives
from them, for any start and any number of cycles:

```text
words that left ++ words still inside  =  words inside at first ++ words that entered
```

`..._order` says this about every stretch of cycles in which the queue runs, thus
without a reset or flush. `..._fresh` says that after a reset or flush the queue
starts empty, so the words that left are exactly the first ones that entered.
Neither theorem says that a word leaves at all.

If the wires that announce a push or a pop are not exact, for example because a
push into a full queue is ignored, the claim uses the pointer itself: a word
enters if the write position moves.

[Sixteen handwritten styles](../tests/fifos/styles.sv) are part of the tests. Not
recognized: queues with two clocks, buffers of more than 64 words, and queues that
misbehave when they are pushed while full.

## False assertions

An assertion of the source ends as proved, false or open. For one that is not
proved, [falsify.py](../verilog2lean/falsify.py) looks for a run on which it fails:
first at random, then with a SAT solver on up to 32 cycles from the start.

```text
FALSE: assert:no_loss (fifo.sv:41.5-41.40) fails in sample 6 of a run in the report. Lean checked the run. Icarus Verilog on the source: confirmed.
open: assert:in_order (no failure within 32 samples)
```

* The JSON report lists the inputs and registers of every sample.
* Lean's kernel replays the run on the circuit, sample by sample. `Run.replayed` in
  [Play.lean](../Verilog2Lean/Play.lean) turns that into a theorem about the
  model: the run begins with the reset, or in the declared initial state,
  meets every `assume` of the source, and makes the assertion false.
* [confirm.py](../verilog2lean/confirm.py) writes a test bench for the run and replays it in
  Icarus Verilog on the original source. This does not depend on the model. If the simulator
  cannot read the source, the report says so.

Inputs are free apart from the `assume` statements. So a false assertion can also
mean that an assumption about the inputs is missing.

[Another command](interfaces.md) writes assertions for the rules of standard
interfaces, and checks them in the same way.

## How facts are found

1. The circuit runs on random inputs. They favor constants that the design
   compares with. If random inputs rarely meet the assumptions, a SAT solver
   completes them to allowed ones. The solver also looks for runs to values, and pairs
   of values, of small registers that no random run had.
2. [mine.py](../verilog2lean/mine.py) proposes facts that no sample contradicts, and
   [paths.py](../verilog2lean/paths.py) reads others off the circuit.
3. [inductive.py](../verilog2lean/inductive.py) asks CaDiCaL for a counterexample to
   "all proposed facts hold now, so they hold in the next cycle". It drops the
   refuted facts and repeats. The rest is an invariant. Facts are asked about in groups
   that share logic, so one hard group does not take the others down.
4. [bounds.py](../verilog2lean/bounds.py) looks for ranges and lists of values of single registers without samples:
   it starts with the first value and adds each value that one more cycle can reach.
   This finds the limit of a counter that no random run fills. For a register that an enable loads from a table, the
   premise is that the enable is on in the first sample.
5. The same loop checks which sample facts and transitions follow.
6. Facts that follow from others are dropped. Assertions always stay.

If an assertion or a rule of an interface does not follow, or nothing is found, the tool tries more:

* many more guesses, such as "if this state, then these two registers are equal",
* an induction that assumes two cycles in a row, later three or eight,
* clauses from counterexamples. The solver shows a state from which the assertion fails. If no run
  came close to that state, the tool guesses a clause that excludes it, tries to prove the clause as well, and so on.

A second method, [exact reachability](#exact-reachability), adds small register
groups whose joint values say more.

## How Lean checks them

CaDiCaL writes a proof in LRAT form. Lean's kernel replays it, on clauses that
it derives from the circuit itself. So neither the solver nor the Python
encoder needs trust. A mistake in either makes the proof fail.

| File | Content |
| --- | --- |
| [Refute.lean](../Verilog2Lean/Refute.lean) | A checker for reverse unit propagation. `refutes_sound`: no assignment satisfies a refuted clause list. |
| [Blast.lean](../Verilog2Lean/Blast.lean) | Clauses for every circuit expression at every width. `blast_sound`: the values of a real evaluation satisfy them. |
| [Play.lean](../Verilog2Lean/Play.lean) | Evaluation of one run with natural numbers. `Run.replayed`: the assertion is false at the end of the run. |
| [Queue.lean](../Verilog2Lean/Queue.lean) | From laws about each cycle to the order of all words. |
| [Induct.lean](../Verilog2Lean/Induct.lean) | A window of consecutive cycles. `check_sound`: premises imply goals in every window. `Claim.holds`: induction over time. |

`view_register`, `view_input` and `view_observe` tie the environment in which
facts are stated to the state, the inputs and the observed outputs.

The theorems use only `propext`, `Classical.choice` and `Quot.sound`, and never
`Lean.ofReduceBool`. The checker is written for the kernel: it uses recursors
and the natural number operations that the kernel computes directly. A step of
a solver proof costs about a tenth of a millisecond. Proofs are split so that
each theorem stays within memory, and [slim.py](../verilog2lean/slim.py) first leaves out all logic that
the solver's proof does not use. If all proofs together would take too long, the last facts are dropped.

### When Lean's time ends

`--timeout SECONDS` bounds Lean's work, 900 seconds without it. The file is ordered so that an early end
still leaves something: first the invariant, then queues, resets, assertions and failing runs, and last the facts about one cycle.
A large invariant is split into stages, the cheap ones first. Each stage with those before it is an
invariant on its own, and `Claim.Kept.more` in Lean carries it over to the next.

If the time or the memory ends, the tool keeps the theorems that Lean has finished, cuts the file after the last of them, and reports
only these. It prints how many facts it left out, and the report has their number as `claims_left_out`. An
assertion among them is listed as open. If Lean rejects anything, nothing counts.

[Tests](../tests/test_induct.py) compare both encoders clause by clause, and
require that Lean rejects a correct proof when one constant of the circuit changes.

## Exact reachability

For a register group of at most eight bits, the tool computes every value
reachable from reset. It splits the logic behind the group into at most 16 free
bits and cuts what does not fit. A cut wire can take any value, so a cut can
lose a true invariant and cannot admit a false one.

[Sweep.lean](../Verilog2Lean/Sweep.lean) evaluates the logic on all assignments
at once. A wire bit is a natural number with one bit for each assignment. The
kernel computes AND, OR and XOR on these numbers directly. `always_after` turns
a checked certificate into a theorem about every cycle.

## Limits

* **A fact says what the design does, not what it should do.** If the design has
  a bug, the facts describe the bug. Facts help to review a design and to notice
  a later change. Assertions written by people state intent.
* The search for a failing run starts with the reset that the tool recognizes. If an `assume` in the source
  forbids that reset, the search finds nothing, also if the assertion can fail.
* Division, remainder and products of two variables wider than ten bits can
  have any value in a proof.
* An assertion listed as `open` is not proved. It can still be false.
* A design whose registers can take every combination of values has no invariant. Many memories,
  synchronizers and pipelines are of this kind. The tool then reports only sample facts and transitions.
  [The benchmark](../bench/README.md#proof-coverage-december-26-2026) counts them.
* The searches have time limits, in processor time. For small designs like those in the tutorials none of them is
  reached, and the facts and their order do not depend on the machine. For large designs a slower machine can find fewer facts. Another
  version of Yosys can also change them.
* Memories above about 2,000 bits get no facts about reads and writes, because each such fact needs all
  words twice. A fault in their write enable goes unnoticed.
* The search proposes fixed forms of facts. It finds no loop invariant of an
  arithmetic unit, for example.
* Facts start after one reset sample, or from the declared initial values.
* A reset theorem leaves out registers with very large logic behind them.
* Of concurrent assertions (`assert property`), only [simple ones](translation.md#concurrent-assertions) are supported.
* The import from RTL to the circuit stays trusted, as [described here](translation.md).
