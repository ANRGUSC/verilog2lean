# What the translator accepts and proves

The public input contract is a synthesizable RTL design, its top, the explicit
parameter values and defines, and a choice of observation model. The Python
frontend invokes Yosys, flattens hierarchy and lowers memories into logic and
registers. It converts Yosys JSON into a width-indexed Lean circuit. Lean checks
the generated model and a compiler theorem for all time. A second command
generates proofs of specific properties of that model.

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
| Verilog and SystemVerilog | Yosys synthesis subset with implicit nets disabled. Hierarchy, generates, combinational processes, synchronous blocks and small inferred memories are elaborated externally. Use `--defer` to apply parameters before elaborating the default instance. |
| Operators | Fixed-width arithmetic and logic, comparisons, signed and unsigned extension, shifts, bit selections, reductions, priority selection, concatenation. Operations are checked against a whitelist after synthesis. Division cells and opaque IP are examples of unsupported residual cells. |
| State | Single positive or negative edge by default. Initial state is arbitrary, including registers with init attributes. These attributes are recorded. To rely on a particular power-up state, supply and justify that premise in a separate property. |
| Nondeterminism | By default residual X bits, ambiguous parallel multiplexers and dynamic out-of-range padding are rejected. With `--nondet` they use fresh choice ports, universally quantified by the trace theorem. This can introduce extra behaviors. No fixed zero replacement is assumed. |
| Multiple domains | `--events` makes each clock and edge pair a separate 1-bit event input, listed in the metadata. No event holds the corresponding registers. Simultaneous events read the same old state. Asynchronous resets take priority on every sampled update, including a sample with no edge. Outputs are sampled before updates. Supply an additional sample to observe the result. |
| Observation scope | `--ports-only` expressly excludes output-free Yosys $print diagnostics and records every excluded cell. Assertions and other effectful cells still fail. The default rejects $print too. |
| Limits | The edge-event model is discrete. It has no metastability, setup/hold timing, continuous reset propagation, delta-cycle ordering or constraint that input levels correspond to supplied edges. Exclude internal use of clock values as data unless the environment separately enforces that relationship. |
| Four values | The separate [four-state library](logic.md) proves correspondence under known-value and well-formedness premises. JSON lowering targets two-state synthesis. It does not preserve driver strengths or perform IEEE event simulation. |

The frontend can reject inappropriate netlists. It cannot detect every source
construct ignored or rewritten before JSON emission. In particular, Yosys can
remove delays, translate-off regions, initialization effects, unknowns and
unused logic. A passing result cannot be used as a source simulation theorem.
Use self-contained trusted input files. The source digests cover explicit
files only. Both frontends now reject detected includes, external memory
loads, common delay controls, translate pragmas and selected simulation-only
constructs before invoking synthesis. This conservative lexical guard can
reject inactive preprocessor branches and miss macro-generated constructs.
The sidecar's `source_notes` reports occurrences such as initialization,
case synthesis attributes and case matching modes for review. None of these
checks establishes source-language equivalence. Earlier benchmark revisions
predate the guard. The optional sv2v path adds a second external translator and
records hashes for its executable and converted bytes.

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
