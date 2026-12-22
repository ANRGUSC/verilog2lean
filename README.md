# Verilog2Lean

Translate synthesizable Verilog and SystemVerilog into executable Lean 4 models and check mathematical properties of the generated circuits.

[Read the interactive guide · Where did the carry go?](https://anrgusc.github.io/verilog2lean/) — compare lint, SMT model checking and Lean proofs on a two-bit adder.

## Flagship demo · PicoRV32 runs a compiled C function

For **every pair of 32-bit inputs**, Lean checks that the synthesized PicoRV32 execution circuit completes and stores the unsigned maximum within 48 sampled states. The proof connects all 32 bits of the first store to [RV2Lean](https://github.com/ANRGUSC/rv2lean)'s interpreter for the linked program.

```sh
bash examples/picorv32/run.sh
```

[Read the proof and reproduction guide](examples/picorv32/README.md) · [Inspect the theorem](examples/picorv32/Check.lean)

The demo fetches pinned public sources. Yosys synthesizes the hardware, and Lean checks the resulting unrolled Boolean expressions. The source-to-circuit translation remains trusted. The smaller examples below are self-contained.

Read the [evidence and open obligations](docs/experiments.md) for the proof boundaries and the six-width Lean and Yosys SAT comparison.

## Verify a counter

Use Linux with Python 3.11+, Yosys, Icarus Verilog and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). Run these commands from the project root.

```sh
lake build
python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
python3 -m verilog2lean.known build/Counter.lean --out build/CounterKnown.lean
python3 -m verilog2lean.prove build/Counter.lean --out build/CountProof.lean
```

The [counter](examples/counter.sv) resets to zero, holds when disabled and wraps at 11. Inspect the generated theorem in CountProof.lean for its reset premise and the bound it establishes. The separate known-input certificate checks wiring and proves agreement between two interpretations of the same circuit on known inputs.

## Examples and checks

Run `bash scripts/check.sh` for the Lean build, theorem audits, Python tests, generated proofs and simulation comparisons.

| Example | What to inspect |
| --- | --- |
| [Gray encoder](examples/gray.sv) | A combinational design and its [equation contract](examples/gray.json) |
| [Elastic buffer](examples/slot/) | Safety and progress arguments for a ready/valid interface |
| [Clock domains](examples/domains.sv) | Explicit edge inputs and simultaneous register updates |
| [Differential tests](differential/) | Reproducible Icarus and Lean output comparisons on finite traces |

## Direct SystemVerilog proof

For one synchronous two-state process, [the Lean source reader](source/) parses clocked assignments and proves trace equivalence from a queued-write interpretation to the compiled circuit. Run `bash source/check.sh` followed by `bash source/diff.sh`. Use `bash source/import.sh source/guarded_pair.sv build/DirectExample` for a replayable certificate tied to the input text.

## Sampled assertions

[Infer register properties](properties/) or supply a supported SystemVerilog assertion or controlled English rule. Run `bash properties/check.sh` for independent examples, nonvacuity checks and a negative control. Then run `bash properties/compare.sh` for the matched Yosys SAT baseline.

## VHDL

The [VHDL frontend](vhdl/) supports kernel checking of exact canonical source text for a restricted expression language with clocked feedback. A separate GHDL synthesis route handles a wider set of designs with a trusted synthesis boundary. Install `ghdl-mcode` and run `bash vhdl/check.sh` to exercise both.

## Scope of the proofs

On the synthesis route the [compiler theorem](docs/compiler.md) starts at a typed circuit representation. Source parsing, Yosys elaboration and the Python import of the synthesized netlist remain trusted. A checked property applies to the generated model under the hypotheses in its theorem. Simulation comparisons provide additional test evidence. They cannot establish equivalence for all executions.

Read the [translation limits](docs/translation.md), [four-state semantics](docs/logic.md), [kernel certificates](docs/known.md) and [temporal proof library](docs/temporal.md) before applying the tool to new designs.

Verilog2Lean is distributed under the [BSD 3-Clause License](LICENSE). Third-party tools and examples retain their own licenses.

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
