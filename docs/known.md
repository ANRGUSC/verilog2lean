# Kernel certificates for known input traces

The optional `verilog2lean.known` command proves two facts about a translated
netlist. `Generated.port_valid` discharges the concrete executable validator
by kernel reduction of an equivalent decision procedure. This includes the
declared widths, unique port identifiers, dependency order and slice ranges.
`Generated.known_trace` then instantiates
[`Logic.trace_known`](../Verilog2Lean/Logic.lean) with that proof.
For every two-state initial register bank, every infinite input stream and
every cycle, the four-state interpretation of the embedded values agrees
with the compiled next-state history and sampled outputs.

## Reproduce

From the project root with the pinned Lean toolchain and Yosys on PATH, run

```sh
lake build Verilog2Lean.Logic Verilog2Lean.Certificate
python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
python3 -m verilog2lean.known build/Counter.lean --out build/CounterKnown.lean
python3 -m verilog2lean examples/domains.sv --top domains --events --out build/Domains.lean
python3 -m verilog2lean.known build/Domains.lean --out build/DomainsKnown.lean
lake env lean -DwarningAsError=true build/CounterKnown.lean
```

For sampled-event
models all synthetic edge inputs are explicit. For choice-bearing
netlists each choice port is also a known two-state input at every cycle.

The command compares the model digest, reruns elaboration from the manifest,
and compares source hashes, netlist hash, regenerated code and external
port records. It checks the generated Lean file with warnings as errors
and audits all three printed dependency lists, including the existing
compiler theorem. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. A nonzero exit, missing audit, unexpected dependency or timeout
leaves the attempt unresolved. See the certificate's sibling JSON report
for status and elapsed seconds. The log contains Lean output when the
checker exits normally. Change the default 180-second Lean budget with
`--timeout`. Large netlists may exceed simplifier or kernel resources.

## Kernel reduction

The [binary trie](../Verilog2Lean/Trie.lean)
stores a width at each numeric identifier. Lookup after insertion is proved
for every pair of keys. Using this lemma the [certificate checker](../Verilog2Lean/Certificate.lean)
simulates every input declaration, register declaration, gate check, output
check and expression lookup. `Certificate.equivalent` proves **equal
acceptance and rejection** for every circuit and input declaration list.
The generated theorem still concludes the original `design.valid` predicate.

The driver rewrites with this theorem and uses `decide +kernel` on the
concrete circuit. The
[regressions](../tests/Compiler.lean) check a valid circuit, missing input,
duplicate declaration, wrong width and a slice beyond its input. The checker
also passed on the counter, Gray encoder, elastic slot, packed selection and
sampled clock-domain examples.

## Limits

The agreement is an unbounded theorem of two interpretations of one IR.
It assumes known initial values and known external inputs, with the
four-state mask cleared. General X/Z traces, source elaboration, synthesis
equivalence, physical clock schedules and the intended functional
specification each require further arguments. A successful certificate
cannot establish any of them in isolation. See [logic.md](logic.md).
