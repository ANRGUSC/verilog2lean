# Reproducible evidence and open obligations

This page describes the state of December 17, 2026, before the automatic proofs. For later results see the
[release notes](release-notes/0.1.0.md) and the [benchmark](../bench/README.md).

The [reference CI run](https://github.com/ANRGUSC/verilog2lean/actions/runs/50036188901) checks [this revision](https://github.com/ANRGUSC/verilog2lean/commit/8bd4d4b75e5fdffe0b08dc9b295c81e0804716de). The [workflow](../.github/workflows/verify.yml) fixes the commands and Lean version and writes JSON artifacts. All examples on this page are self-contained.

## Which part is proved?

| Input | Statement checked in Lean | Boundary |
|---|---|---|
| [Clocked SystemVerilog](../source/) | For every accepted string, queued assignments and the compiled netlist produce the same register history and sampled outputs. The worked example also proves explicit next-state equations. | One two-state process in the documented grammar. The source semantics are a definition in Lean. Agreement with the language standard remains a separate question. |
| [Canonical VHDL](../vhdl/) | Check literal text, register and combinational semantics, known-value traces, and reset behavior for the feedback example. | Specific rendered syntax, widths and operations. The larger synthesis route relies on GHDL and Yosys. |
| [Sampled assertions](../properties/) | Prove overlapping and following-edge implications for arbitrary initial state and infinite input histories. Each positive rule also has an enabling witness. | The rule parsers, Yosys and Python import are trusted. A discovered property can describe what the RTL does without capturing the designer's intention. |
| [General synthesized input](compiler.md) | The two evaluators agree on the typed IR for every clock. [Known-input certificates](known.md) add wiring and lifted four-state agreement. | Elaboration and import remain outside this compiler theorem. |
| [Ready/valid buffer](../examples/slot/) | Safety, stability and progress under stated receiver assumptions. | Unconditional availability and eventual acceptance are different obligations. |

CI tests 13 distinct positive assertion instances across four workloads and separately checks the negation of one intentionally false assertion. Five of the positive assertions also start from [controlled English](../properties/bank.english). These yield byte-identical normalized SVA and Lean proof files. They count once. The generated assertions and the handwritten contract are different evaluation modes.

## Matched comparison

Run the following from the repository root after installing the workflow dependencies. Use a fresh output directory. The [method](../properties/README.md) explains the two-frame equivalence and all timing exclusions.

```sh
bash properties/check.sh
bash properties/compare.sh
python3 -m properties.scale --out build/scale
```

The register bank has one data register. At each of six widths the experiment infers the same three obligations covering reset, hold and capture. The trial order balances both position and predecessor. The 36 Lean runs checked 108 property instances including repeats, 108 guard witnesses and 36 compiler-trace agreements. The SAT path independently translated the normalized implications and confirmed implication validity and guard satisfiability. The two tools share source elaboration. The Lean guard statement covers every prefix, while the SAT guard query needs only one satisfying valuation.

| Bits | Lean seconds | SAT seconds | Lean peak KiB | SAT peak KiB | Generated Lean bytes |
|---:|---:|---:|---:|---:|---:|
| 8 | 0.5057 ± 0.0142 | 0.0509 ± 0.0010 | 544220 | 20604 | 6661 |
| 16 | 0.5065 ± 0.0068 | 0.0640 ± 0.0004 | 544340 | 20528 | 6674 |
| 32 | 0.5055 ± 0.0037 | 0.0876 ± 0.0021 | 544108 | 23036 | 6674 |
| 64 | 0.5209 ± 0.0064 | 0.1440 ± 0.0030 | 544216 | 26776 | 6674 |
| 128 | 0.5086 ± 0.0091 | 0.2724 ± 0.0060 | 542160 | 34508 | 6687 |
| 256 | 0.5162 ± 0.0129 | 0.5788 ± 0.0119 | 542328 | 48424 | 6687 |

The table gives median ± median absolute deviation over six fresh-process trials per width. Memory is the largest child peak across those trials. Runtime includes the measured verification steps after imports. Installation and the initial library build are excluded. Provider token use was unavailable and is recorded as null. The Lean run stayed near half a second with higher memory use. SAT was faster at five widths. These measurements apply to one register family on one CI runner. They say little about designs with deeper control or multiple interacting registers.

## Next research tests

1. Prove translation for independent concurrent processes and shared scheduling regions. Require an explicit semantics or rejection for ambiguous order.
2. Extend guard and invariant discovery to interacting registers. Check a proposed invariant for initiation and consecution before using it in a proof. *Done since, see [automatic proofs](invariants.md).*
3. Compose timing and fairness across handshakes with explicit reset and cancellation rules.
4. Expand the canonical VHDL grammar and verify elaboration for generics and hierarchy.
5. Freeze independent design families and specifications before a blinded study. *Design families are frozen in the [benchmark](../bench/README.md), and specifications are not.* Count frontend refusals, unresolved proofs, timeouts and disproved specifications separately. Keep simulation and external decision procedures separate from Lean kernel results.
