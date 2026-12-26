# Benchmark on public RTL

The benchmark measures how much ordinary RTL the translator accepts and
whether the accepted models behave like their source. It references public
projects by commit and contains none of their code.

```sh
python3 -m bench.corpus fetch --root ../rtl
python3 -m bench.corpus index --root ../rtl
python3 -m bench.run --root ../rtl --split development --simulate 4
python3 -m bench.run --root ../rtl --split heldout --simulate 1
python3 -m bench.proofs --root ../rtl --split development --every 8
python3 -m bench.proofs --root ../rtl --split development --formal
python3 -m bench.proofs --root ../rtl --split development --rules --every 6 --offset 2
```

Requirements beyond the main toolchain are Verilator 5, `yowasp-yosys` for the
slang front end and optionally sv2v. A full pass takes about an hour on two
cores.

## Sample and split

[projects.json](projects.json) pins 177 projects by commit. The index takes up to 25
modules from each, chosen by a salted hash, and drops testbenches and
duplicates. `manifest_sha256` and its two successors freeze the lists.

| Set | Modules | Added |
|---|---:|---|
| `development`, `heldout` | 1,280 and 315 | first |
| `heldout-2` | 541 | before the work on proofs |
| `development-2`, `heldout-3` | 652 and 554 | before the work on correctness |

The split is by family, since projects of one author share style and code.
Projects whose results were read before the split can only be in the
development set. The other families are ordered by a hash and held out until
they supply a fifth of the sample: 315 modules from 18 projects in 17 families.

**Held-out results are reduced to totals before anything is printed or saved.**
Do not work around this. Once someone reads a held-out failure, the set no
longer measures generality. Add new families for the next milestone instead.

## Grades

| Grade | Meaning |
|---|---|
| not elaborated by the reference | Neither Yosys nor slang elaborates the module alone with default parameters. It needs a vendor cell, a generated file, a type parameter or an interface connection. Outside the denominator. |
| nothing to observe | The module has no output and no assertion. Outside the denominator. |
| accepted, refused | The translator's result in automatic mode. |
| refused as required | The reference reports conflicting drivers, and the translator refuses. |
| accepted with a shared tri-state net | The reference reports every net with several tri-state drivers. The translator reads them. Outside the denominator. |
| accepted despite a conflict | A soundness failure. |

The denominator therefore covers modules that ordinary tools can process in
isolation. It does not say how much of a typical SystemVerilog code base stands
alone.

## Simulation

Verilator parses the original source on its own. Both sides run 80 random
cycles with three samples each. A difference is acceptable on bits that the model
leaves open. Any other difference goes to a four-state Icarus run on the same
stimulus. The model passes only if it denies no bit that Icarus knows. If it
denies one, the design is a mismatch. If Icarus cannot judge, it is
inconclusive. Both need an investigation, unless the translator already declared that
the source has a race or an incomplete sensitivity list. Those count separately. Agreement on one stimulus is evidence and
not a proof.

[differential/hardware.py](../differential/hardware.py) complements this with
four-state Icarus runs. There every x or z of the source must stay open in the
model.

## Results of December 22, 2026

Tools: Yosys 0.52 as a YoWASP build, slang from YoWASP Yosys 0.72, sv2v 0.0.13,
Lean 4.35.0, Verilator 5.020, Icarus Verilog 12. The held-out row is commit
`77e91b7`. The development row is a full run at `cc26b84`, with the 15 designs
affected by later fixes graded again.

| Split | Eligible | Accepted | Compared | Agree | Declared reading | Undecided |
|---|---:|---:|---:|---:|---:|---:|
| Development | 830 | 827 (99.6%) | 724 | 723 | 0 | 1 |
| Held out | 258 | 257 (99.6%) | 241 | 238 | 3 | 0 |

*Agree* includes designs that match up to open bits, and designs where Icarus
sides with the model against Verilator. *Declared reading* means that the
translator had already reported a race or an incomplete sensitivity list, and
the simulators then differed from the synthesis reading. The undecided design
has a parameter value of zero that gives it no ports to select from.

What the table leaves out:

* 422 development modules and 56 held-out modules do not elaborate alone.
* 105 development models and 16 held-out models were not compared. Verilator
  rejects the source, the module has a bidirectional or array port, the model
  is too large, or a run exceeded its time limit.
* Of the three development refusals, one is a combinational loop. One exhausts
  the stack of the WASM build and passes with a native Yosys. One exceeds the
  time limit.

This was the second look at the held-out totals. The first, at `ca1d53a`, had
258 of 259 accepted and three undeclared mismatches. No held-out design was
opened. Simulating every development design then exposed two wrong models: case
hints that drop the branch order, and struct members read as new nets. Small
handwritten designs exposed the undeclared races. A next milestone needs new
held-out families.

### Second held-out set

With the translator of December 22, `heldout-2` had 322 eligible modules and 321
accepted (99.7%). Of these, 280 agreed with simulation, 3 agreed up to open bits,
and in 3 Icarus sided with the model against Verilator. 28 were not compared and 5
exceeded the time limit. **Two disagreed.** The next round opened these two, and only these.
Both were wrong models:

* A constant computed with real numbers. Yosys takes `40'h8000000000` for a negative
  number there. Such sources now go through slang, which rejects this one for another reason.
* A latch beside clocked registers, in a model with one sample for each clock edge. It now has
  samples between the edges, and agrees.

## Automatic proofs, December 23, 2026

```sh
python3 -m bench.proofs --root ../rtl --split development --every 8 --offset 3
python3 -m bench.proofs --root ../rtl --split heldout-2
python3 -m bench.proofs --root ../rtl --split heldout-2 --formal
```

The first held-out set had served one round of work on proofs. So this round
froze a second one, `heldout-2`, before any change: 541 modules from 29 new
families. All rows below are commit `fb28a4b`, and each held-out set was scored
once with it.

| Split | Sequential designs | Invariant or assertion | Any behaviour | Visible faults caught | All faults caught |
|---|---:|---:|---:|---:|---:|
| Development, every 8th module | 90 | 56 (62%) | 81 (90%) | 498 of 703 (71%) | 575 of 960 |
| Held out | 206 | 108 (52%) | 189 (92%) | 1,124 of 1,697 (66%) | 1,208 of 2,124 |
| Held out, second set | 264 | 142 (54%) | 243 (92%) | 1,367 of 2,158 (63%) | 1,509 of 2,808 |
| *Before this round:* held out | 206 | 87 (42%) | | | 276 of 1,740 |
| *Before this round:* second set | 264 | 92 (35%) | | | 375 of 2,136 |

*Any behaviour* also counts designs with only facts about samples or
transitions. A fault is one random change of a gate, constant or reset value. It is *visible*
if an output differs in some random run. A fault counts as caught if the same facts
no longer hold for the changed circuit. Only designs with a checked proof get faults, so
the totals of two rounds have different denominators. A caught fault shows that
the facts pin down the behaviour. It does not show that the behaviour is right.

`--formal` takes modules with an `ifdef FORMAL` section, whose authors wrote
assertions for bounded model checkers or induction with their own helper invariants.

| Split | Designs with assertions | All proved | Assertions proved |
|---|---:|---:|---:|
| Development | 47 | 18 | 1,914 of 3,204 |
| Held out | 9 | 4 | 203 of 231 |
| Held out, second set | 5 | 2 | 121 of 343 |

**This last table is withdrawn.** The tool took an `assume` in an `initial` block for an
assumption about every cycle. Many suites start with `initial assume(i_reset)`, so their
designs never left reset, and the proofs said little. [Corrected numbers](#correctness-december-24-2026)
are below. The first table hardly depends on assumptions.

These held-out samples are small. 22 development suites do not translate, mostly
because files with bus properties are missing or incomplete in the public
repository. The six PicoRV32 suites among the translated ones are nearly the
same source.

Known weaknesses:

* **The queue theorem did not carry over.** It recognizes 16 of the FIFO modules
  in the development set and no design in either held-out set, where 25 module
  names contain fifo or queue. Recognition was built on development FIFOs. The
  cause is unknown, since no held-out design was opened.
* In this run the search for queues took time from the search for invariants. One
  development suite, `axildouble`, fell from 290 assertions to 122, and its proof timed out. A
  later commit bounds that search, and the solver finds 290 again. Lean then ran out
  of memory on the 8 GB machine, so they are not checked.
* Seven designs exceeded a memory limit and three a Lean time limit, counting both tables.
* Lean rejected no claim as false.

## Correctness, December 24, 2026

This round asks whether a design does what it should: [counterexamples for false
assertions](../docs/invariants.md#false-assertions), [rules of standard interfaces](../docs/interfaces.md),
`assert property`, and more kinds of queues. Except where noted, commit `92aa395` was
scored once on the third held-out set.

### Translation

| Split | Eligible | Accepted | Agree with simulation | Disagree |
|---|---:|---:|---:|---:|
| Development, commit `a3e74a6` | 830 | 825 (99.4%) | 233 of 274, every 3rd module | 0 |
| Held out, third set, tool before this round | 295 | 295 | 229 of 298 | 4 |
| Held out, third set | 295 | 291 (98.6%) | 228 of 294 | 4 |
| Held out, third set, second look at `a3e74a6` | 295 | 291 (98.6%) | 228 of 294 | 4 |

*Agree* counts the same cases as above. The others were skipped, too slow, or differ under
a declared reading. The new refusals come from stricter rules.

The first look also counted three designs *accepted despite a conflict*. The grade was too
coarse: the reference reports every shared tri-state net. The second look counts those apart, and all three are of this kind.

The second development set showed one wrong model, and its cause: Yosys 0.52 reads `'1` as 1 in a
parameter or an enumeration, so `localparam logic [7:0] ones = '1` became 1. Such
sources now go through slang. This did not change the four disagreements in the held-out
set. They may be wrong models. Nobody opened them, so their cause is not known.

**Later, on December 26,** the set was spent and the four were opened. A run on all 554 modules gave the same
totals, 228 of 294 and these four. One was a wrong model:

| Design | Cause | Who was right | Now |
|---|---|---|---|
| `Verilog_ASIC_Design:RegisterFile` | A memory with words `[0:63]` and byte writes `mem[a][8*i +: 8]`. Yosys counts the bits of such a write from the other end, and swaps the bytes. | Icarus and Verilator. By 11.5.1 of IEEE 1800-2017, bit 0 is the leftmost. **The model was wrong.** | Such sources go to slang, since the review of December 26 also from a list of declarations. |
| `apple2efpga:jt6805_ctrl` | The microcode is read from `6805.uc`. The model had it. The tool only listed images with usual endings such as `.hex`, so the harness did not give this file to the simulators, and their memory stayed empty. | The model | Each image whose name is a string in the source, or that Yosys reports as read, is listed and hashed. [One case is left out.](../docs/assumptions.md#how-the-source-is-read) |
| `apple2efpga:jt6805` | The same, as it contains `jt6805_ctrl` | The model | The same |
| `apple2efpga:jtframe_6805mcu` | The same, as it contains `jt6805` | The model | The same |

All four now agree. With the changes, the spent set gives 291 of 295 accepted as before, and 232 of 294 agree with
none that disagrees. This is development data now and no held-out result. The table above keeps the numbers of its day. Smallest tests of both causes:
`test_part_of_an_upward_memory_word` and `test_memory_images_of_any_name_are_recorded` in
[test_fidelity.py](../tests/test_fidelity.py).

### Rules of interfaces

`--rules` writes a checker for each recognized interface. The tool then proves each rule,
or finds a run that breaks it.

| Split | Designs with rules | Rules | Proved | Broken by a run | Open | Runs shown by Icarus |
|---|---:|---:|---:|---:|---:|---:|
| Development, every 6th module | 23 | 186 | 145 (78%) | 25 | 16 | see below |
| Held out, third set | 24 | 144 | 63 (44%) | 32 | 49 | 25 of 32 |

* **A broken rule is no proof of a bug.** In 28 of the 32 held-out cases the run depends on
  inputs that belong to no recognized interface, and nothing is assumed about them. Nobody opened the designs.
* The development failures were read by hand, apart from the 17 of `e203_lsu_ctrl`, which break only
  conventions and depend on unconstrained inputs. The other eight replay in Icarus. Two come from an unconstrained input. In
  the other six, the source does break the rule.
* The rules see little of the data. They catch 23 of 188 visible faults in development designs, and 26 of 166 in held-out ones.

### Assertions of the authors

| Development | Assertions | Proved | False on some run | Suites with all proved |
|---|---:|---:|---:|---:|
| This round, commit `2e7d6f7` | 3,396 | 1,876 | 6 | 17 of 47 |

* Lean checked the proofs and runs in this table. The search found 34 more false assertions, mostly
  in suites whose proofs then exceeded the memory of the machine.
* The numbers do not compare with the withdrawn table, since assumptions now say less.
* The third held-out set has no such suite, so there is **no held-out result**.
* A suite can fail with default parameters although its author checked it with others.

### General proofs

| Split | Sequential designs | Invariant or assertion | Visible faults caught | Queues |
|---|---:|---:|---:|---:|
| Development, every 8th module | 90 | 58 (64%) | 504 of 704 (72%) | 3 |
| Held out, third set, every 3rd module | 68 | 39 (57%) | 414 of 580 (71%) | 0 |
| *The same with the tool before this round* | 69 | 39 (57%) | 414 of 588 (70%) | 0 |

**This round did not improve general proofs on unseen designs**, and the queue theorem again
found nothing in the held-out sample. It recognizes 15 of 16 handwritten styles. Whether the sample has queues that it should
recognize is not known.
