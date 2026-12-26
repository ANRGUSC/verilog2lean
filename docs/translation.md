# What the translator accepts and proves

The public input contract is a synthesizable RTL design, its top, the explicit
parameter values and defines, and a choice of observation model. The Python
frontend invokes Yosys, flattens hierarchy and keeps each memory as one packed
register. It converts Yosys JSON into a width-indexed Lean circuit. Lean checks
the generated model and a compiler theorem for all time. A second command
generates proofs of specific properties of that model.

[All assumptions, trusted parts and refused constructs](assumptions.md) are in one list.

## Strict and automatic settings

By default the translator refuses anything that needs an interpretation: an
unknown value, a second clock, an asynchronous reset, a delay, a latch. Every
refusal of this kind names the option that would admit the construct.

```sh
python3 -m verilog2lean design.sv --top design --auto --out build/Design.lean
```

`--auto` starts from the strict settings, adds one named option at a time and
prints the reason for each. The sidecar records them under `relaxations`. The
same model results from passing those options by hand. If the Yosys parser
fails, it tries the slang front end of YoWASP Yosys and then sv2v, when
installed, and records each failure. A Yosys before 0.52 is not tested and is refused.

| Option | Reading it applies |
|---|---|
| `--nondet` | Each value that the source leaves open becomes a fresh input. Theorems hold for every value. |
| `--events` | One edge input for each clock and polarity. Admits several clocks and asynchronous resets. |
| `--levels` | Clocks are ordinary level inputs. Edges come from comparing consecutive samples. Admits derived and gated clocks. Give each new input combination a few samples to settle. |
| `--latches` | A latch is transparent within a sample and stores its value at the end of it. Beside clocked registers it needs `--events`, since inputs may change between two clock edges while the latch is open. |
| `--tristate` | A bidirectional port `p` becomes an input for the outside drive, an output for the resolved value and an output `p$oe` for the drive enable. The outside drive is ignored on enabled bits, so contention is not modeled. |
| `--assertions` | An RTL assertion becomes a one-bit output that is 1 when the assertion holds. An assumption is also only an output, and never restricts a theorem about the model. [Automatic proofs](invariants.md) take it as a premise. In an `initial` block either counts only in the first sample, and in a clocked process only at the edges of its clock. |
| `--opaque` | Outputs of a cell without a body take any value at every sample. |
| `--zero-delay` | `#` delays and specify blocks have no effect. |
| `--pragmas` | `translate_off` text is skipped. |
| `--edge-order` | Every edge-triggered process reads values from before the edge. The source leaves the order open when one such process assigns with `=` and another reads the result, and simulators may disagree. |
| `--full-sensitivity` | A level-sensitive process reacts to every signal that it reads, as in synthesis. A simulator reacts only to the listed ones. |
| `--undriven` | A net without a driver takes any value. Needs `--nondet`. |
| `--implicit-nets` | An undeclared identifier is a one-bit net. |
| `--late-declarations` | With `--slang`, a name may be declared after its first use. |
| `--ports-only` | Display statements are dropped and listed. |

Real arithmetic, such as a constant computed from a clock period, always goes through
slang. The Yosys parser reads some constants wrongly beside a real number: `8'hff * 1.0` gives -1.

## Concurrent assertions

The open front ends refuse `assert property`. The translator first [rewrites](../verilog2lean/sva.py) a
simple one into a few registers and an immediate assertion in the same place, and records
the text of both. Supported are one clock, `disable iff`, `|->`, `|=>`, delays `##n` and `##[a:b]`,
repetition `[*n]`, the sampled value functions such as `$past` and `$rose`, named properties and
sequences, and default clocking. `assume property` works the same way. `cover property` has no effect.

Anything that can wait forever, such as `##[1:$]`, several clocks, and assertions built by
macros are refused. Three details of the reading:

* A disable condition counts if it holds at a clock edge, not if it only holds between two edges.
* An attempt begins at the first edge or later. Before it, `$past` and its relatives see unknown values.
* At most 64 clock edges are looked back.

[A test](../tests/test_sva.py) compares random properties with a separate implementation of these rules on random traces.

## Reading an output

The .lean file defines `Generated.design`. The neighboring JSON file records
source hashes, parameters, tool version, synthesis passes, diagnostics, number
and width of every gate and register, and port IDs. A value is addressed as
`env width id`. Inputs and state use distinct IDs. Outputs reflect the old state
and the current inputs. All registers update from that same snapshot. IDs can
change when Yosys changes. Always regenerate models and properties together.

`#guard design.valid ...` is an executable consistency check for widths, slices,
producers, unique IDs and topological order. The validator has an independence
theorem for accepted circuits. The guard is not a proof term for a concrete
circuit's validity. The compiler trace theorem holds even without that guard.
The [compiler reference](compiler.md) identifies its exact starting point.

| Surface | Behavior |
|---|---|
| Verilog and SystemVerilog | Yosys synthesis subset with implicit nets disabled. Hierarchy, generates, combinational processes and synchronous blocks are elaborated externally. Includes and memory images are resolved, read and hashed, with [one exception](assumptions.md#how-the-source-is-read). Use `--defer` to apply parameters before elaborating the default instance. `--slang` and `--sv2v` select other parsers. |
| Operators | Fixed-width arithmetic and logic, division and remainder, comparisons, signed and unsigned extension, shifts, bit selections, reductions, priority selection, concatenation. Operations are checked against a whitelist after synthesis. A divisor that can be zero needs `--nondet`, since the source leaves that result open. |
| State | Single positive or negative edge by default. Initial state is arbitrary, including registers with init attributes. These attributes are recorded. To rely on a particular power-up state, supply and justify that premise in a separate property. A register of the global clock (`(* gclk *)`) changes in every sample. `$initstate` is a register that is 0 from the second sample on. |
| Nondeterminism | By default residual X bits, ambiguous parallel multiplexers and dynamic out-of-range padding are rejected. With `--nondet` they use fresh choice ports, universally quantified by the trace theorem. This can introduce extra behaviors. An X that no execution can select needs no choice. Two processes that write one memory word at the same edge leave the result open. |
| Multiple domains | `--events` makes each clock and edge pair a separate 1-bit event input, listed in the metadata. No event holds the corresponding registers. Simultaneous events read the same old state. Asynchronous resets take priority on every sampled update, including a sample with no edge. Outputs are sampled before updates. Supply an additional sample to observe the result. |
| Memories | A memory of n words is one register of n times the word width. Word a starts at bit a times the width. A read outside the declared range is open and a write there has no effect. `--expand-memory` maps each word to its own register instead. |
| Observation scope | `--ports-only` expressly excludes output-free Yosys $print diagnostics and records every excluded cell. Assertions and other effectful cells still fail. The default rejects $print too. |
| Limits | The edge-event model is discrete. It has no metastability, setup/hold timing, continuous reset propagation, delta-cycle ordering or constraint that input levels correspond to supplied edges. Exclude internal use of clock values as data unless the environment separately enforces that relationship. |
| Four values | The separate [four-state library](logic.md) proves correspondence under known-value and well-formedness premises. JSON lowering targets two-state synthesis. It does not preserve driver strengths or perform IEEE event simulation. |

The frontend can reject inappropriate netlists. It cannot detect every source
construct ignored or rewritten before JSON emission. Seven measures limit that
risk.

* Driver checks run before any optimization. Yosys otherwise resolves a net
  with two drivers to a constant.
* Every optimization keeps don't-care bits. A plain `opt -full` replaces them
  and yields theorems about values that the source leaves unknown.
* The hints `unique`, `priority`, `full_case` and `parallel_case` are removed.
  A simulator takes the first matching branch whatever they say. Synthesis may
  assume that no conflict happens and would fix a different value.
* A Yosys diagnostic must match a known harmless pattern. Any other message
  stops the translation.
* A scan of the processes finds blocking assignments that race between edges
  and incomplete sensitivity lists, also where a called function hides the signal from
  `always @*`. The sidecar lists each name under `readings`.
* Sources that the Yosys parser is known to read wrongly go to slang, or are refused.
* A lexical guard rejects `force`, `fork` and similar constructs, delays and
  translate pragmas. It judges only text that conditional compilation keeps.

Models generated before these checks existed can be wrong for sources with
conflicting drivers or explicit X values. Regenerate them.

The sidecar's `source_notes` reports occurrences such as initialization,
case synthesis attributes and case matching modes for review. None of these
checks establishes source-language equivalence. `python3 -m
verilog2lean.crosscheck build/Design.lean` reads the sources with two
independent front ends and asks Yosys to prove the netlists equal. The optional
sv2v path adds a second external translator and records hashes for its
executable and converted bytes.

## Generating properties

```sh
python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
python3 -m verilog2lean.prove build/Counter.lean --out build/CounterProof.lean
```

The miner looks for constant low bits on outputs and candidate upper bounds
on registers compared to constants and driven by a direct synchronous reset.
For the counter, the first reset edge establishes count ≤ 11 for any starting
value. The step proof preserves that bound for both enable values, for reset
and for wraparound. Induction gives the bound after every later clock. Neither
the bound nor the preservation step is supplied as an assumption.

A JSON contract replaces discovery with explicit named obligations. The
[Gray code example](../examples/gray.json) states an independent algebraic
specification. The prover can generalize internal wires in the final output projection.

* `low` takes an output port, number of low bits and expected unsigned value.
* `bound` takes a register name, maximum unsigned value, reset input and active polarity.
* `equation` takes an output, equal-width inputs in `args`, and `op` from
  `add`, `sub`, `mul`, `bitOr`, `bitAnd`, `xor` or `gray`.

Before emitting a proof, the driver re-elaborates the recorded sources, checks
the model and netlist hashes, and regenerates every obligation. The JSON
result is marked checked only when the entire Lean file passes with warnings
as errors and the dependency audit accepts each target. Proof search is
incomplete. An unresolved candidate can be false or beyond the tactics.
The negative test deliberately requests a false slice property. It must fail.

## Certifying register lowering

After creating a model, run a separate register check with its original files
still present. The following commands use mixed rising and falling edges.

```sh
python3 -m verilog2lean examples/domains.sv --top domains --events --out build/Domains.lean
python3 -m verilog2lean.registers build/Domains.lean --out build/Edges.lean
```

The [cell semantics](../Verilog2Lean/Register.lean) define sampling directly in
terms of pin values, control polarities and optional clock events. Lean proves
that lowering these records to multiplexers preserves the update at every
width, including when enable and reset conflict. The definitions cover DFF,
DFFE, SDFF, SDFFE, SDFFCE, ADFF and ADFFE. The last two require event mode.
The control-priority regression distinguishes SDFFE from SDFFCE when reset
is asserted while enable is inactive.

The [certificate generator](../verilog2lean/registers.py) re-elaborates the
sources, checks hashes and separately decodes the cell controls. Lean checks
by definitional equality that the entire emitted next-state bank is this
lowering. It proves the compiled step equals simultaneous sampling of those
records on the reference wires. It trusts pin decoding, cell selection, shared
wire IDs, event assignments and elaboration. A fresh unknown value on a raw
register pin can make the second decoding ambiguous. Certification rejects
that case and empty banks. A successful general compiler check alone does
not imply the separate register certificate succeeded.

## Proof report integrity

A contract is a nonempty JSON list. The checker rejects duplicate keys,
unknown fields, missing fields and unrecognized operations. An invalid
contract cannot fall back to discovery. A new attempt marks the result
unresolved before elaboration, so a previous success cannot survive a
changed model or interrupted proof run under the same output name.
Success requires the exact multiset of expected declaration names and a
clean dependency audit. The report includes the Lean invocation's elapsed
time and the Linux peak child RSS for the driver process, including
elaboration. Run the CLI in a fresh process for comparable memory figures.
