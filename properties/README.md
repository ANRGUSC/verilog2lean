# Inferring and checking sampled assertions

The checker takes synthesizable Verilog or SystemVerilog and, optionally, a
separate file containing concurrent assertion statements. Run from the project
root with Yosys, Python and the pinned Lean toolchain on PATH.

```sh
lake build Verilog2Lean.Validate
python3 -m properties.check properties/bank.sv --top bank --out build/inferred
python3 -m properties.check properties/bank.sv --top bank --contract properties/bank.sva --out build/written
bash properties/check.sh
```

The command checks every supplied statement as a theorem. On the bank,
discovery infers reset, hold and capture behavior directly from register
connections. The user-supplied contract also checks the combinational
acceptance signal. An example of the capture rule follows.

```systemverilog
write_data: assert property (@(posedge clk) rst_n && load |=> q == $past(d));
```

At every sampled edge where reset is inactive and load is asserted, the
output sampled at the following edge must equal the data input at this edge.
There is no stability assumption on next-cycle inputs. The input
values can differ at every sample, even during reset. See the
[positive assertions](bank.sva) and the [negative control](incorrect.sva)
that omits the reset guard on this same local example.

## Exactly what is checked

[Temporal.lean](Temporal.lean) defines a guard, a relation on sampled
frames and a theorem lifting a universal same-frame or one-step obligation
to every sample of every infinite execution. Generated proofs reason over
the actual compiled netlist, with arbitrary initial register contents.
For an input-only guard, Lean also proves that every finite input prefix
can be extended with a sample that enables the check. For a guard on an
exposed register, Lean instead proves that some initial state and input
activate the guard. This second certificate does not claim reachability
from a particular reset state. Both obligations must pass. These checks
rule out an impossible antecedent in the specified model. They do not
certify that a useful requirement was chosen.

The output directory is reserved for generated files. Inspect
`normalized.sva` and the numeric port map in `report.json` alongside
`Check.lean`. Each `sample_k` and `effect_k` corresponds to statement
number `k`, starting at one. Lean input bank indices refer to the current
sample. `compiledObserve` reads pre-edge outputs. Primed arguments refer
to the selected consequence frame. Neither `sample_k` nor `effect_k`
can call an external checker. All assertion and guard theorems undergo a
dependency audit. Their allowed foundations are propositional
extensionality, quotient soundness and classical choice. Run
`lake env lean -DwarningAsError=true build/written/Check.lean` to replay
the generated Lean file directly.

The JSON report records synthesis commands, source and netlist hashes,
model and theorem hashes, normalized assertions, audit results, elapsed
seconds, and Linux child peak RSS in KiB. The RSS is a process high-water
mark, so run a new Python process for each measurement. The timeout applies
to the Lean subprocess. A parser rejection, missing obligation, timeout or
proof failure cannot be reported as a checked run. A failed proof alone
does not establish falsity.

## Supported grammar and limits

* Submit a nonempty list of `assert property (@(edge clk) A op C);`
  statements, optionally prefixed by a simple `label:`. The edge must be
  `posedge` or `negedge` matching the unique synthesized clock. Only
  line comments are recognized. Use ordinary unescaped signal names.
* `A` is `1'b1` or a conjunction using `&&` of distinct sampled
  conditions. A condition can be a one-bit signal, its logical negation or
  an equality between a port and an exact-width unsigned literal. Literals
  require a decimal width and one of `'b`, `'d`, `'h` with no padding or
  truncation across widths, signed literals, underscores or unknown digits.
  Guards may use primary inputs other than the clock or whole registers
  directly exposed as outputs.
* `|->` checks the same frame. `|=>` checks the following frame.
  `C` can be an output condition or an equality between an output and
  another equal-width port at the consequence frame. With `|=>` only,
  `$stable(output)` compares the output at the two frames and
  `output == $past(port)` compares against the antecedent frame.
* There is no `disable iff`, implicit reset policy, arbitrary delay,
  unbounded repetition, integral truth conversion, multiple clocks,
  strength semantics or four-state sampling. This is synthesis-level
  two-state sampling. Clock data dependencies, event scheduling, simulation
  races and asynchronous sampling require separate treatment.
* Inference examines direct full-width output registers. It derives
  synchronous reset values, enable-off stability and input capture. It
  respects reset and enable polarity and handles both priority orders.
  It records missing direct ports. Inference is incomplete. Structural
  candidates express implementation behavior, which is why separate
  independently written requirements remain important.
* The SVA parser and generator in [check.py](check.py), synthesis,
  port mapping and import into the typed circuit are trusted. Re-parsing
  the normalized form checks round-trip consistency only. The kernel
  theorem concerns the generated Lean specification on the generated
  model. See [translation limits](../docs/translation.md).

Use `-P W=32` to instantiate a parameter. Each instance is a separate
theorem. The demonstration suite covers both reset priority orders, both
clock polarities, a counter, a 32-bit bank and rejection controls.

## Checking a negation

```sh
python3 -m properties.check properties/bank.sv --top bank \
  --contract properties/incorrect.sva --refute properties/first-edge.json \
  --out build/negation
```

In refutation mode supply exactly one assertion and assign every non-clock
input an in-range unsigned integer. The proof instantiates the proposed
universal theorem at cycle zero with a zero register bank and that constant
input stream. Lean must prove that the antecedent holds and that the asserted
consequence leads to a contradiction. The resulting theorem is the negation
of the original all-traces proposition. The report says `refuted` only
when the negation passes the kernel and dependency checks. If these
particular inputs do not disprove the claim, the status is `unresolved`.
