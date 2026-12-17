# A direct synchronous SystemVerilog reader

This optional route starts at an HDL string. [Reader.lean](Reader.lean) is a total executable definition inside Lean. The input to [Example.lean](Example.lean) is exactly [guarded_pair.sv](guarded_pair.sv), included at elaboration with `include_str`. No synthesis tool, external parser, or intermediate file generator participates.

Run from the repository root with the pinned Lean toolchain.

```sh
bash source/check.sh
bash source/diff.sh
bash source/import.sh source/guarded_pair.sv build/PairExample
```

The second command requires Icarus Verilog on PATH and compares both outputs after each of 256 edges to the generated Lean evaluator. These are finite diagnostics, separate from the proof.

The third command accepts your own source and a new destination directory. It snapshots the input, compiles a [Lean module](Artifact.lean.in) against this exact snapshot, emits its port IDs and widths, and prints the axiom dependencies of both the acceptance theorem and the universal simulation theorem. Only a successful return certifies a result. Run the importer again with a fresh destination after any edit. Each module can be imported into a Lean proof with the destination directory on `LEAN_PATH`. Keep the generated `input.sv` together with `Artifact.lean` for replay.

## Scope

A design has one ANSI module, the first port `input bit clk`, one or more additional ports and exactly one `always_ff @(posedge clk)` statement. Every additional port repeats `input bit` or `output bit`, with an optional decimal packed range `[high:0]` up to 4,096 bits. Use simple alphanumeric/underscore identifiers starting with a letter or underscore, either beginning with an underscore or ending in `_i`, `_o` or `_rtl`. Clock is implicit in edge sampling and cannot be read as a data operand. Signal IDs start at 1 in declaration order after the clock, with declared widths as a second key. Every output is a register.

* Statements include `begin … end`, nested `if … else` with optional else, and whole-output nonblocking assignments. A hold needs no assignment.
* Unsigned, equal-width operands support `+`, `-`, `*`, `&`, `|`, `^`, `==`, `<`, unary `~` and ternary `?:`. Parenthesize each binary and ternary operation separately. All tests require one bit. Decimal literals require an explicit width and must fit, e.g. `8'd255`.
* The reader rejects duplicate or undeclared ports, writes to inputs, unequal operand widths, trailing tokens, unknown operators and syntax outside the grammar. Use plain source without comments, preprocessing, implicit casts, local declarations, slices or other processes.

## What the proof establishes

[Nonblocking.lean](Nonblocking.lean) evaluates guards and RHSs on one pre-edge snapshot and produces an ordered list of write events. The last queued write to each coordinate wins. The compiler instead builds muxes over the old state. A target's pending expression is the fallback when a later write is disabled. A pending expression never replaces the signal read by a later RHS.

1. `Term.lower_correct` connects independent two-state word expression evaluation to the existing typed IR.
2. `synth_correct` proves equivalence between a target's mux expression and folding the entire event queue at that coordinate, for any incoming expression, any nested statement and any environment.
3. `step_correct` and `observe_correct` connect this to the existing indexed, compiled netlist evaluator. Outputs are sampled before each rising edge.
4. `Reader.compile_trace` proves equality of register state and observation for any accepted input string, any initial bank, any input stream and any edge number. The clocked interpretation can specialize to zero-initialized SystemVerilog bits. Allowing arbitrary initial state also covers reasoning from intermediate states.

The theorem starts from this reader's interpretation of text. Correspondence of its grammar, port typing and event rules with the external language standard remains a specification boundary. It makes no statement about a separate front end, four-state execution, analog behavior, event regions involving concurrent processes or generated hardware after synthesis.

## Concrete certificate

The importer also checks the module's register, input and output identifiers and dependencies using the [executable certificate](../Verilog2Lean/Certificate.lean). It derives `VerifiedRTL.all_known` from [the lifting theorem](KnownTrace.lean). Starting from a two-state initial bank and inputs embedded as known values, the four-state evaluator agrees with the event queue for every clock. This theorem does not cover unknown inputs. The importer rejects dependencies outside the standard Lean foundations of propositional extensionality, choice and quotient soundness.
