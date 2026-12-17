# Inferring and checking sampled assertions

The checker takes synthesizable Verilog or SystemVerilog and, optionally, a
separate file containing concurrent assertions in SVA or controlled English.
Run from the project root with Yosys, Python and the pinned Lean toolchain on PATH.

```sh
lake build Verilog2Lean.Validate
python3 -m properties.check properties/bank.sv --top bank --out build/inferred
python3 -m properties.check properties/bank.sv --top bank --contract properties/bank.sva --out build/written
python3 -m properties.check properties/bank.sv --top bank --english properties/bank.english --out build/english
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

## Writing a rule in English

The [English version](bank.english) of the capture rule uses one line.

```text
Rule `write_data` triggers on every rising edge of `clk` when `rst_n` is high and `load` is high. At the next rising edge, `q` must equal the value of `d` at the triggering edge.
```

Use the exact wording, punctuation and backticks shown. Each nonblank line
contains two sentences. The [parser](english.py) accepts a closed grammar.

* Name the rule and the clock. Specify a `rising` or `falling` edge. Omit
  the entire `when` clause for an unconditional check. Otherwise join
  conditions with ` and `. Each condition names a signal, followed by
  `is high` or `is low` for one bit, or e.g. `is the unsigned 8-bit value 3`
  for a vector. Write vector widths and values in decimal.
* Use `At the triggering edge` for `|->` or `At the next rising edge`
  for `|=>` on a rising clock. On a falling clock use `At the next falling edge`.
  After the comma, name the output followed by `must` and a requirement.
* Use `be high`, `be low` or e.g. `equal the unsigned 8-bit value 0`
  for a constant. To sample a port at the consequence edge, use
  ``equal the value of `d` at that same edge``. For a next-edge check,
  ``equal the value of `d` at the triggering edge`` uses `$past(d)`,
  and `be unchanged from the triggering edge` uses `$stable`.

All three input modes emit `normalized.english` and `normalized.sva`.
The checker reparses both and requires exact equality of the typed rules,
including labels, order, widths as bound to ports, sample frames and history
operators. Formatting, literal radix and SVA comments are normalized away.
For the bank, CI also requires byte-identical Lean obligations and normalized
SVA across both written inputs. This second run adds no distinct properties
to the benchmark. Round trips test consistency. The English and SVA parsers
remain trusted, and arbitrary prose is outside the supported language.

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

## Matched Yosys SAT comparison

Run `bash properties/check.sh` first and then `bash properties/compare.sh`.
The latter writes one JSON object per design run to `build/sampled/matched.jsonl`.
For an individual comparison use, for example,
`python3 -m properties.sat_compare build/sampled/bank`. Use only trusted
local report directories. The command re-elaborates their source paths.

The [SAT baseline](sat_compare.py) checks the circuit, theorem, audit and
assertion digests against the local artifacts, then re-reads the original
RTL in Yosys with a generated, separate observer. Both routes share the
parser, port interpretation, and Yosys frontend. The SAT route has its
own assertion translation, without the Lean IR or compiled circuit in the
SAT problem. For each rule it asks whether the implication can be false
and, independently, whether the guard can be true.

Two symbolic frames suffice for **this restricted logic**. Any violation at
any clock supplies a possible first-frame state and inputs, one state
transition, and second-frame inputs. Conversely, because the initial
registers are arbitrary, any such violating pair is the start of a legal
trace of the generated machine. For overlapping implications the observer
registers both sides from the first frame. Lean verifies both directions of the corresponding frame reductions in
`same_iff` and `following_iff`. The SAT command skips first-frame
observer outputs, so arbitrary observer initialization is irrelevant.
For following-edge implications it registers only the trigger and sampled
history. Ports and register values are defined but arbitrary. The comparison
rejects initialized state and uses a single active clock. This completeness
argument would not suffice for reset-reachable-state reasoning or eventual
response. SAT satisfiability of a guard is weaker than Lean's
`CanEnable`, which quantifies over every prefix. The external solver's
results are separate from the kernel proofs.

The [alignment test](test_sat.py) checks sensitivity to history versus
current inputs and to overlapping versus following sampling. Timing in each
row measures a fresh process's work after imports. Lean time includes the
first elaboration, proof generation, compilation and audit. SAT time includes
re-elaboration, the consistency checks and observer construction, followed
by synthesis and two SAT questions per assertion. The recorded setup
component excludes the second synthesis. Both include subprocess startup.
Each RSS value is the largest child peak, not aggregate process-tree memory.
Tool installation, the initial Lean library build and time waiting for an
external runner are outside the benchmark. The negative case gives Lean a
witness and SAT searches for a witness, so these timings measure different
tasks. Never extrapolate across designs from this small suite.

## Measuring width scaling

From the repository root on Linux, choose a fresh output directory.

```sh
lake build Verilog2Lean.Validate
python3 -m unittest -v properties.test_scale
python3 -m properties.scale --out build/sampled/scale
```

The [width experiment](scale.py) specializes the synthetic bank at 8, 16,
32, 64, 128 and 256 bits. Each specialization must discover and prove
exactly reset, hold and capture with the expected guards and sample frames.
This gives 18 distinct width and property combinations. Repetitions measure
performance and add no new verification coverage. The explicit five-rule
contract is excluded.

Each of the six default trials visits every width once. The order follows
a balanced Latin square. Within a block of six, each width occupies each
position once and each ordered pair of different widths occurs once as
adjacent entries within a trial. Successive pairs of trials reverse the
order. Use `--trials 2` for a short run with equal mean positions or
`--trials 1` for a smoke test. Reports identify incomplete blocks. Use
multiples of six for the fully balanced schedule.

The two commands run sequentially in fresh Python processes for every
pair. Lean uses one thread. SAT runs second because its inputs include
the corresponding audited assertion file and proof digest. Width order
is balanced independently of that fixed tool order. Shared operating
system caches, startup and machine load can affect comparisons.

* `summary.md` reports the median of each internal timing described above,
  the unscaled median absolute deviation (MAD), the maximum recorded child
  RSS and the generated Lean source size. With one trial, MAD is zero by
  construction.
* `report.json` also records every observation, whole-command wall times
  including Python startup, RSS distributions, schedule, tool versions,
  coverage and hashes of the source, netlist, model, both assertion formats,
  proof and SAT observer. Token usage is unavailable. The trial directories
  preserve individual Lean and SAT artifacts.
* The run fails on missing evidence, proof or guard failure, altered
  assertions, or any per-width hash drift across trials. A report is
  marked `checked` only after the full requested schedule passes. The
  experiment measures one regular circuit family. It cannot establish
  scaling on unrelated hardware or a theorem for arbitrary widths.
