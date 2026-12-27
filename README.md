# Verilog2Lean

Translate synthesizable Verilog and SystemVerilog into executable Lean 4 models and check mathematical properties of the generated circuits.

[Read the interactive guide · Where did the carry go?](https://anrgusc.github.io/verilog2lean/) — compare lint, SMT model checking and Lean proofs on a two-bit adder.

[Read the PicoRV32 interface-contract case study](https://anrgusc.github.io/verilog2lean/case-studies/picorv32/) — how bounded model checking, RTL simulation, and Lean model evaluation complemented one another.

## Install and learn

* [Install](docs/install.md) the Python package and the Lean library, on Ubuntu 24.04, Debian 13 or macOS, or in a Lake project of your own.
* [Six tutorials](docs/tutorials/README.md) for hardware engineers who are new to Lean: a first proof, a FIFO, a false assertion, interface rules, your own design, and a system from its blocks.
* [Release notes](docs/release-notes/0.1.0.md): what is proved, what is tested and what is assumed.

## Flagship demo · PicoRV32 runs a compiled C function

For **every pair of 32-bit inputs**, Lean checks that the synthesized PicoRV32 execution circuit completes and stores the unsigned maximum within 48 sampled states. The proof connects all 32 bits of the first store to [RV2Lean](https://github.com/ANRGUSC/rv2lean)'s interpreter for the linked program.

```sh
bash examples/picorv32/run.sh
```

[Read the proof and reproduction guide](examples/picorv32/README.md) · [Inspect the theorem](examples/picorv32/Check.lean)

The demo fetches pinned public sources. Yosys synthesizes the hardware, and Lean checks the resulting unrolled Boolean expressions. The source-to-circuit translation remains trusted. The smaller examples below are self-contained.

Read the [evidence and open obligations](docs/experiments.md) for the proof boundaries and the six-width Lean and Yosys SAT comparison.

## Verify a counter

The commands below run in a checkout, from the project root. They need Python 3.11+, Yosys 0.52 or later, Icarus Verilog and the Lean toolchain pinned in [lean-toolchain](lean-toolchain). With the package installed, `verilog2lean prove` is the same as `python3 -m verilog2lean.prove`, and so on for the other commands.

```sh
lake build
python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
python3 -m verilog2lean.known build/Counter.lean --out build/CounterKnown.lean
python3 -m verilog2lean.prove build/Counter.lean --out build/CountProof.lean
```

The [counter](examples/counter.sv) resets to zero, holds when disabled and wraps at 11. Inspect the generated theorem in CountProof.lean for its reset premise and the bound it establishes. The separate known-input certificate checks wiring and proves agreement between two interpretations of the same circuit on known inputs.

## Prove what a design does in every cycle

```sh
python3 -m verilog2lean examples/fifo.sv --top fifo --auto --out build/Fifo.lean
python3 -m verilog2lean.invariants build/Fifo.lean --out build/FifoProof.lean
```

The second command finds and proves facts about the [FIFO](examples/fifo.sv) without any hint, such as `count[2:0] = wptr - rptr`, `count <= 8`, `dout = mem[rptr]`, and when each pointer moves. It proves that the FIFO loses, repeats and reorders no word over any number of cycles. It also proves assertions in the source, as for this [arbiter](examples/arbiter.sv). A SAT solver finds each proof, and Lean's kernel replays it on clauses that it derives from the circuit. [Read how](docs/invariants.md).

An assertion that is not proved may be false. Then the tool looks for a run on which it fails, Lean checks the run, and Icarus Verilog replays it on your source. Simple `assert property` statements work too.

## Check the rules of an interface

```sh
python3 -m verilog2lean.interfaces tests/interfaces/lite.sv --top lite --out build/Lite.lean
```

This recognizes AXI, AXI-Stream, Wishbone, APB, valid/ready and FIFO ports by their names. It writes the rules of each interface as assertions around the design, and proves each rule or shows a run that breaks it. [Read what it checks](docs/interfaces.md).

## Prove a system from its blocks

```sh
bash examples/compose/check.sh
```

FIFOs, skid buffers, pipeline stages and merges with valid and ready each get a contract: every word leaves once and in order. If the senders keep each offer until it is taken, the receiver does not refuse forever and no further reset comes, no word waits forever. Lean proves the contract of the whole system from those of its blocks, for the flat circuit of the top module and for all time. Exchange a FIFO for another one, and the same system theorem applies. [Read how, and use it on your own blocks](docs/composition.md).

## Use your own design

`--auto` starts from strict settings and adds only the options that a design needs, such as several clocks, latches, bidirectional ports or open values for unknowns. It prints the reason for each and records it beside the model. [The translation guide](docs/translation.md) explains what every option assumes.

The [benchmark](bench/) measures acceptance and simulation agreement on 3,342 modules from 177 public projects. On another 888 modules from 56 projects of other authors, frozen beforehand and scored once, 70% of the sequential designs got a proved invariant or assertion. [Results](bench/README.md#the-fourth-held-out-set-scored-december-26-2026).

## Examples and checks

Run `bash scripts/regress.sh quick` for a check in a few minutes, and `bash scripts/regress.sh full` for everything. [This table](docs/regression.md) says what each test guards, and what no test guards.

| Example | What to inspect |
| --- | --- |
| [Gray encoder](examples/gray.sv) | A combinational design and its [equation contract](examples/gray.json) |
| [Elastic buffer](examples/slot/) | Safety and progress arguments for a ready/valid interface |
| [Composition](examples/compose/) | Contracts of eight stream blocks, five systems built from them, and blocks that break their contract |
| [Clock domains](examples/domains.sv) | Explicit edge inputs and simultaneous register updates |
| [Differential tests](differential/) | Reproducible Icarus and Lean output comparisons on finite traces |
| [Independent fixtures](differential/README.md#independent-fixtures) | 140 designs by an author who had not seen the translator, compared bit by bit in Lean, Icarus and Python |
| [Hardware tests](differential/hardware/) | Latches, gated clocks, pads, division and memories against four-state Icarus runs |

## Direct SystemVerilog proof

For one synchronous two-state process, [the Lean source reader](source/) parses clocked assignments and proves trace equivalence from a queued-write interpretation to the compiled circuit. Run `bash source/check.sh` followed by `bash source/diff.sh`. Use `bash source/import.sh source/guarded_pair.sv build/DirectExample` for a replayable certificate tied to the input text.

## Sampled assertions

[Infer register properties](properties/) or supply a supported SystemVerilog assertion or controlled English rule. Run `bash properties/check.sh` for independent examples, nonvacuity checks and a negative control. Then run `bash properties/compare.sh` for the matched Yosys SAT baseline.

## VHDL

The [VHDL frontend](vhdl/) supports kernel checking of exact canonical source text for a restricted expression language with clocked feedback. A separate GHDL synthesis route handles a wider set of designs with a trusted synthesis boundary. Install `ghdl-mcode` and run `bash vhdl/check.sh` to exercise both.

## Trust Boundary & Known Limitations

* **Combinational** equations relate settled outputs to inputs at one sample.
  They say nothing about propagation delays, glitches or timing closure.
* **Sequential** properties depend on the chosen edge and initial state.
  In a single-clock nonblocking process, right-hand sides read the old
  registers and writes take effect together. At edge t, `|->` checks that
  sample while `|=>` checks the next one. In the latter consequent,
  `$past(data)` means data at t. A blocking race can invalidate this reading.
* **Reset** is an input. Registers can start arbitrarily. For a synchronous
  reset, require an active edge with the correct polarity before relying on
  reset values. The event model treats asynchronous controls as levels.
  It does not verify recovery or removal timing.
* **Clock-domain crossings** need an explicit edge schedule (`--events`)
  or sufficiently sampled levels (`--levels`). Coincident edges read the
  pre-update state. Stable inputs around edges are assumed. A digital trace
  cannot establish metastability safety or validate a physical synchronizer.

### Negative control for sampled transfers

Run `python3 -m unittest -v properties.test_handshake` with Yosys (set
`YOSYS=yowasp-yosys` for YoWASP). The SAT observer must find an enabled
transfer in both variants of [this sink](properties/handshake.sv) and
reject only the stale capture. Run `bash properties/handshake.sh` with
Lean for the additional proof, failed proof attempt and audited negation.

Starting at zero (also reachable after one reset edge), set reset low
and valid, ready and data high. The next sample must show one. With
`BUG=1`, the sink captures the old zero from `previous` even as it writes
one there. The [witness](properties/transfer.json) exercises the guard.
A failed proof alone would leave the assertion unresolved.

### Scope of the proofs

On the synthesis route the [compiler theorem](docs/compiler.md) starts at a typed circuit representation. Source parsing, Yosys elaboration and the Python import of the synthesized netlist remain trusted. A checked property applies to the generated model under the hypotheses in its theorem. Simulation comparisons provide additional test evidence. They cannot establish equivalence for all executions.

Read [all assumptions, trusted parts and refused constructs](docs/assumptions.md), the [translation guide](docs/translation.md), [four-state semantics](docs/logic.md), [kernel certificates](docs/known.md) and [temporal proof library](docs/temporal.md) before applying the tool to new designs.

Verilog2Lean is distributed under the [BSD 3-Clause License](LICENSE). [Third-party tools and examples](THIRD_PARTY.md) retain their own licenses. To cite it, use [CITATION.cff](CITATION.cff).

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
