# Verifying VHDL with Lean

This command sends self-contained VHDL-2008 sources through GHDL synthesis,
then through the existing Yosys and Lean flow. Every successful run checks
a concrete wiring certificate, the compiler trace theorem, and agreement
of the two-state and lifted four-state interpretations on known traces. For
a restricted source language, the optional source proof checks the literal
VHDL text and the functional behavior of the resulting model together.

## Run it

Use the repository's pinned Lean, Python 3.11+, GHDL and Yosys. The reference
environment uses Debian trixie packages `ghdl-mcode` (5.0.1) and `yosys`
(0.52). Run from the project root. Every output directory must be new.

```sh
lake build
python3 -m vhdl vhdl/examples/combine.vhd --top combine \
  --mode canonical --out build/vhdl-combine

python3 -m vhdl vhdl/examples/pipeadder.vhd --top pipeadder \
  --mode canonical --out build/vhdl-pipe

python3 -m vhdl vhdl/examples/accumulator.vhd --top accumulator \
  --mode canonical --out build/vhdl-accumulator

python3 -m vhdl vhdl/examples/addword.vhd vhdl/examples/word_sum.vhd \
  --top word_sum --mode synthesis -g width=17 \
  --contract vhdl/examples/word_sum.json --out build/vhdl-hierarchy

lake env lean -DwarningAsError=true build/vhdl-pipe/Certificate.lean
bash vhdl/check.sh
```

| Mode | What the proof connects | Example |
| --- | --- | --- |
| `canonical` | Literal source rendering, independent unsigned expression semantics and compiled output for all input streams | [combine](examples/combine.vhd) computes the bitwise XOR of modular sum and difference. [pipeadder](examples/pipeadder.vhd) registers a sum. [accumulator](examples/accumulator.vhd) uses a feedback register with synchronous reset and enable. |
| `synthesis` | Externally synthesized model and the stated Lean contracts | [word_sum](examples/word_sum.vhd) instantiates [addword](examples/addword.vhd). Tests specialize this hierarchy at 4, 17 and 32 bits and prove output equals modular addition at each width. |

## The source certificate

[Canonical.lean](Canonical.lean) defines terms built from two equal-width
unsigned ports `a` and `b`, with fully parenthesized binary `+`, `-`, `and`,
`or` and `xor`. Arithmetic wraps at the port width. A design has one output
`y` and optionally a single rising-edge register. The syntax fixes layout,
IEEE imports, port order, descending ranges and a final newline. Use the
three example files as exact templates. A Python reader proposes the tree
with at most 32 nested operations along each path. An unsupported source
or an unproved simplification fails the request. No automatic fallback
switches the proof to synthesis mode.

* `Term.lower_correct` proves once for all expressions and widths that lowering
  directly to the typed circuit language preserves the expression value.
* `Generated.source_exact` proves in the kernel that the proposed tree prints
  the entire ASCII input string embedded in the certificate, with matching
  width and, for feed-forward designs, latency. Even comments or reformatting outside the template
  prevent this equality.
* For feed-forward designs, `Generated.source_trace` separately proves that for any initial state, any
  infinite stream and any sample `t`, the compiled netlist output at
  `t + latency` equals the expression on the input words at `t`. A sample
  advances the clocked circuit by one active edge. Its initial output is
  unconstrained. The combinational case has latency zero.

## Clocked feedback

The [accumulator](examples/accumulator.vhd) reads its own output using
VHDL-2008 semantics. At each rising edge it clears the register when
`rst` is high. Otherwise, if `en` is high it adds `a xor b` modulo 256
to the previous register value. With both controls low it holds the value.
The grammar permits other widths and updates of the form
`y <= (y op expression);` using the same five operators and expression
language as above. The register can start in any two-state value.
The output at time zero is that initial value. Edge `t` uses inputs at
`t` and produces the output at `t+1`.

* `Feedback.lower_correct` proves for every width that the direct lowering
  to a synchronous register with reset priority implements the source step.
  `Generated.source_register` checks the independently synthesized step
  against this lowering. The register index comes from the generated model.
* `Generated.source_step` and `Generated.source_read` check the actual
  compiled update and observation. `Generated.source_state` uses induction
  over time. `Generated.source_trace` concludes the observed word equals
  the source recurrence at every sample for arbitrary inputs, initial
  register contents, reset and enable schedules.
* `Generated.source_reset` proves two traces with common inputs and
  different initial states agree after any reset edge and forever
  thereafter. `Generated.source_four_trace` lifts output agreement to the
  four-state interpreter for known values.

## Source trust boundary

The source check compares two independent routes from a given design to
its output. The synthesis tools can reorder the gates and still pass if
the resulting expression equality can be proved. A general proof of GHDL,
the IEEE standard packages, or event scheduling is outside this result.
Review the embedded text against the source, the named port-to-index map
in `Model.json`, and the selected clock interpretation. File acquisition,
the port bindings and the adequacy of this two-state source definition
remain trust boundaries.

## The synthesis certificate

List files in dependency order. This mode accepts integer or Boolean
top-level generics using repeated `-g NAME=VALUE`, case-insensitively.
`--events` selects the [sampled-edge model](../docs/translation.md).
Only requested [JSON contract](../docs/translation.md) obligations are
checked in addition to wiring and interpretation. Omitting `--contract`
in synthesis mode supplies no functional specification. GHDL analysis,
elaboration, synthesis, generated Verilog and Yosys import remain trusted
in this mode. No VHDL source-equivalence theorem is generated here.

Use trusted, self-contained designs. The scanner conservatively rejects
detected timing controls, external libraries, translation pragmas, PSL,
assertions, reports, file effects, inout, nonbinary literals and selected
simulation features. It may overreject. It cannot detect every behavior
synthesis erases. Diagnostics from either tool, unresolved cells, residual
choices and failed proof obligations cause a nonzero exit. Initial state is
arbitrary. Delta cycles, nine-valued resolution, physical timing, and
initialization are outside the two-state synthesis model.

## Evidence and controls

Each run writes `report.json` with status, trust scope, source digests,
GHDL version and launcher digest, synthesis arguments, artifact digests,
theorem names, Lean dependencies, elapsed seconds and Linux peak child
RSS in KiB. Token counts are unavailable. The launcher can be a wrapper,
so its digest alone does not pin the backend or installed libraries.
The staged input files use names in command-line order. The converted
`design.v`, `Model.lean`, `Model.json`, `Certificate.lean` and `lean.log`
are available for review. Yosys records path-dependent source locations,
so the netlist digest can change with the output directory. Run in a
fresh process to compare peak memory. Set `GHDL` or `YOSYS` to override
the executables. `--timeout` sets per-command budgets for GHDL and Lean.
The Yosys frontend uses its own timeout.

The [test suite](check.sh) includes rejection tests and mutates the
embedded VHDL assignment, synthesized operation and reset wiring separately. A
successful positive control is required first. Each mutation must be
rejected by Lean at its respective proof obligation.

[Independent simulation](differential.py) runs as part of that suite with
Icarus Verilog (`iverilog` and `vvp`) installed. Run just this comparator
with `python3 -m vhdl.differential`. It checks the VHDL simulated by GHDL
against the synthesized Verilog simulated by Icarus and an integer oracle
for every pair of 8-bit inputs in `combine`. In the same 65,536 cycles it
checks a deterministic subset of the 16-bit adder pairs after each rising
edge and compares a 65,536-edge accumulator trace. The accumulator test
resets at cycle zero and every 251 cycles and disables updates at every
third cycle, exercising both reset/enable combinations, hold, and
wraparound. These are finite differential tests. The separate Lean proofs
quantify over all two-state input streams.
