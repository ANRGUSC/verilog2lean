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
