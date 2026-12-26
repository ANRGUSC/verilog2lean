# Comparing source RTL with generated Lean

Run from the repository root with Icarus Verilog (`iverilog` and `vvp`), Yosys and the pinned Lean toolchain on PATH.

```sh
lake build
python3 -m unittest differential.test_runner
python3 differential/run.py --report build/differential.json
python3 differential/run.py --mode native --report build/differential-native.json
python3 differential/run.py --case shifts
```

All executions consume the same packed inputs. Icarus compiles the original RTL directly, then independently compiles a Verilog export obtained by rerunning the translator's Yosys synthesis command. A discrepancy at this stage localizes a problem to the synthesis and re-emission path. A third execution uses the public translator and appends a Lean driver to each generated model. Each fixture has a fresh enclosing namespace so the batch can share a single Lean invocation. The driver compares the IR interpreter and compiled program at every step, checking next registers and observations. The independent port declaration in [run.py](run.py) fixes names, widths and packing order. A width change, unknown sampled bit, changed clock, incomplete trace or mismatched output fails the run.

The default `--mode eval` runs the interpreter through `#eval`. The optional `--mode native` compiles the same driver with Lean's C backend and links it with `leanc` and the Lake build outputs. Both execute the IR and the stack program. The [cache implementation](Evaluate.lean) materializes each gate map before sampling ports. Its `Program.cachedTick_correct` theorem proves equality to the functional-update semantics for every input and state. This theorem covers the evaluator optimization. The source RTL comparison is finite simulation evidence.

| RTL fixture | Vectors | Observations | Coverage within the fixture |
|---|---:|---:|---|
| [Arithmetic](arithmetic.sv) | 2,048 | 2,048 | All binary operand combinations, mixed signedness, wraparound, comparisons and reductions |
| [Shifts](shifts.sv) | 4,096 | 4,096 | All 5-bit operands and 7-bit counts, including overshifts and widened and truncated contexts |
| [Hierarchy](hierarchy.sv) | 512 | 512 | Nine instances at two parameter values, generated part selects, concatenation and replication |
| [Wide](wide.sv) | 512 | 512 | 67-bit by 35-bit multiplication and wider-than-machine-word results |
| [Memory](memory.sv) | 512 | 1,023 | Read before write, live read after write, same-address collisions and two independent nibble enables |
| [Sequential](sequential.sv) | 512 | 1,023 | Synchronous active-low reset, hold, swap, bypass, overflow and concurrent register updates |
| **Total** | **8,192** | **9,214** | **Finite simulation evidence** |

For clocked cases, Lean starts at zero and the first rising edge resets every architectural register in both executions. Only the first pre-reset observation is omitted because Icarus registers initially have unknown values. Inputs remain stable during each transition. We sample before the rising edge and again after the falling edge with no intervening updates to data inputs. Clocked rows are consecutive cycles of one deterministic trace per fixture. They do not quantify over initial states or all traces.

The shift fixture includes a regression where logical right shift of signed five-bit `10000` by seven-bit `0000001` in a five-bit context must give `01000`. Sign-extending to the count width before the operation would give `11000`.

The optional report records source, model, stimulus and observation hashes, tool versions, elapsed times and the Linux peak child RSS across the run. The per-case Lean times measure evaluation and trace I/O. Wall time includes synthesis, simulations, translation and Lean elaboration for the entire batch. This memory figure describes the largest child process, excluding the Python parent and any aggregate process-tree peak. No model API calls are part of the run. Run a case individually for its memory measurement. Neither agreement on these inputs nor exhaustive binary input enumeration for the two small combinational fixtures establishes correctness of the translator for general SystemVerilog.

## Recorded runs

All four executions agreed on all sampled outputs. Both runs used `LEAN_NUM_THREADS=1` on a shared Linux machine, with identical source, model, input and output hashes. These are individual measurements with other jobs running. They illustrate how compilation time affects this batch and do not establish a general speedup.

| Lean execution | Batch wall time | Sum of evaluation times | Peak child RSS |
|---|---:|---:|---:|
| [Interpreter](eval.json) | 13.961 s | 8.431 s | 479,496 KiB |
| [Native](native.json) | 20.575 s | 0.742 s | 534,052 KiB |

## Independent fixtures

```sh
python3 -m differential.independent --report build/independent.json
python3 -m differential.independent --only expr/
```

An AI agent that had not seen the translator wrote [140 designs](independent/) from the rules of IEEE 1800-2017, each with
its stimulus and a reference model in Python. They were committed in `681b4df` before the translator ran on any of them, and
have not changed since. [The author's notes](independent/README.md) say how.

Each design runs in four-state Icarus and in the reference, and its model in the Python circuit simulator and in
Lean. Every output bit is compared before, at and after each clock edge. A known bit of the source must be possible in
the model, for the whole run at once. A bit that is x must stay open in the model. Where Icarus 12 does not parse a source, it runs
what sv2v makes of it (11 designs). It parses neither for one design, and is wrong on another
(`hierarchy/port_resize`). There the reference decides alone.

| Result, [full report](independent.json) | Fixtures |
|---|---:|
| Everything agrees, or the reference and the model agree and the remark is about a simulator | 122 |
| Refused, as asked by the author | 4 |
| Refused although the author expected support | 7 |
| Differs from the simulator under a reading that the sidecar declares, or on an unknown condition | 5 |
| Has a value where the simulator forgot that two unknowns are the same | 2 |
| **Unexplained** | **0** |

129 designs have a model. Lean evaluated 45,030 observations of them. Of 1,029,495 known source bits, the models leave 259 open and
exclude 752, all in the five designs above. [causes.json](causes.json) gives the cause and the clause of the
standard for each of the 20 designs with a remark. The run fails if a new difference appears or a listed one goes away.

**The first run found three wrong models**, all from the Yosys parser: a cast to a signed type, a write
`o[i -: 4]` that begins below the vector, and an inout argument of a task. Two more differences from simulation were not
declared: a function that hides a signal from `always @*`, and a set beside a reset. Small variants of these sources
showed two more wrong models: an index that leaves an inner dimension, and memory bits fixed to 0 before their first write. The review then showed three more: a write that begins below
a memory word, a part of an upward memory word in a list of declarations, and a chosen place inside a concatenated target.
A systematic probe of these writes showed a fourth, `o[i -: 4]` on a vector `[0:7]`. All are fixed, declared or refused now, with
[a test for each](../tests/test_fidelity.py). So the numbers above are not a blind score. They show that nothing is left unexplained.

## Random programs

```sh
python3 -m differential.fuzz --count 200 --seed 0
python3 -m differential.fuzz --reduce 3065
```

[programs.py](programs.py) writes random sources with mixed widths and signs, selects, functions, memories, generate loops and
several clocks. [fuzz.py](fuzz.py) compares each with its model as above, and with Verilator.
CI compares the first 40 programs. The last larger run took 200, seeds 0 to 199, on December 26:

| Result | Programs |
|---|---:|
| Agrees with Icarus. In 40 of them, Verilator differs from Icarus. | 160 |
| Refused (14), or not accepted by Icarus (15) | 29 |
| Icarus alone differs from Verilator and the model | 3 |
| Icarus shows x where the model has a value | 2 |
| Undecided in 40 seconds | 5 |
| Both simulators differ from the model | 1 |

80 of the 200 were also evaluated in Lean. The programs that do not agree, as far as they were studied:

* **3065, 3066 and 14: an unknown value in a simulator.** In 3065 an `if` on an unknown register takes the else branch. In 3066 a write to an unknown index has
  no effect. In 14 a condition is x because a select runs past its vector. For every value of the unknown, the source does something else. The model has
  those runs, and Verilator, which has no x, agrees with it.
* **6: a memory read at an unknown address.** Icarus gives x for all bits. The model knows the bits that are the same in every word.
* **73: a `case` on a signed bit with unsigned items.** The value 1 is extended with zeros and matches `3'd1` (12.5 and 11.8.2). Yosys and slang do
  so, as did the author of the fixture `control/case_sizing`. Icarus and Verilator extend the sign here. For a single item Icarus does not.
* **Shift assignments.** Icarus 12 computes the count of `a <<= b + c` in the width of `a`. It has its own width (11.4.1 and 11.6.1), and
  Verilator, Yosys and slang agree. The generator now avoids this form.

Programs 47, 108 and 177 and the five undecided ones (41, 74, 114, 121, 161) were not studied. In 47 and 108 Verilator agrees with the model.

Earlier runs of this comparison led to two fixes: shift counts beyond 31 bits, and carries that Yosys drops at a wider port.
