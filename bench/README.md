# Benchmark on public RTL

The benchmark measures how much ordinary RTL the translator accepts and
whether the accepted models behave like their source. It references public
projects by commit and contains none of their code.

```sh
python3 -m bench.corpus fetch --root ../rtl
python3 -m bench.corpus index --root ../rtl
python3 -m bench.run --root ../rtl --split development --simulate 4
python3 -m bench.run --root ../rtl --split heldout-3 --simulate 1 --shard 1/8
python3 -m bench.proofs --root ../rtl --split development --every 8
python3 -m bench.proofs --root ../rtl --split development --formal
python3 -m bench.proofs --root ../rtl --split development --rules --every 6 --offset 2
```

Requirements beyond the main toolchain are Verilator 5, Icarus Verilog, `yowasp-yosys` for the
slang front end and optionally sv2v. A full pass takes about an hour on two
cores.

`--only`, `--every` and `--shard I/N` take a part of a set. `python3 -m bench.shards PARTS`
adds the totals of all shards of one run, and refuses missing or unlike ones. The
workflow [benchmark.yml](../.github/workflows/benchmark.yml) does this on up to 40 machines. Its input
`tool_ref` grades another commit of the translator, with its own Lean library, on the same designs and
with the benchmark of the branch that runs the workflow. Locally, `V2L_TOOL=DIR` names such a checkout. A change to
the benchmark must therefore keep working with the older translator that it is compared to.

## Sample and split

[projects.json](projects.json) pins 252 projects by commit, of which 233 supply modules. The index takes up to 25
modules from each, chosen by a salted hash, and drops testbenches and
duplicates. `manifest_sha256` and its three successors freeze the lists.

| Set | Modules | Added |
|---|---:|---|
| `development`, `heldout` | 1,280 and 315 | first |
| `heldout-2` | 541 | before the work on proofs |
| `development-2`, `heldout-3` | 652 and 554 | before the work on correctness |
| `heldout-4` | 888 | before the work on composition and interface coverage |

The split is by family, since projects of one author share style and code.
Projects whose results were read before the split can only be in the
development set. The other families are ordered by a hash and held out until
they supply a fifth of the sample: 315 modules from 18 projects in 17 families.

**`heldout-4` was sealed until [its one scored run](#the-fourth-held-out-set-scored-december-26-2026) on December 26, 2026.** The tools still treat it so. Its results are reduced to totals before anything is printed or
saved. Do not open its projects and do not work around this. Once someone reads a held-out failure, the
set no longer measures generality. `fetch` and `index` leave its projects out
unless they get `--sealed`, which is for the scoring job.

`heldout`, `heldout-2` and `heldout-3` are retired since December 25, 2026. Each has been scored
and has served its round. Their rows may now be saved and read, so they are development data. A run on your own machine
saves them in `build/bench/*.jsonl`. The workflow gives totals only on every split, since its logs are public. The
results below are from before that.

### The fourth held-out set

The projects were chosen on December 25, 2026, before any change to the translator of this round:

1. 133 public GitHub projects were listed by topic, name and one-line description, from memory and from
   searches such as `symbiyosys` or `formal verification`: processors, peripherals, bus fabric, cryptography,
   video, signal processing, networking, memory controllers, on-chip networks, FIFOs, accelerators and
   teaching designs. None shares an owner or known author with an earlier family, with one exception. The
   account `freecores` mirrors the work of many authors, so each of its projects is a family of its own, as before.
   It has five earlier projects and three new ones, `8051`, `ha1588` and `pipelined_fft_256`. The author lines
   in their file headers name nobody from the earlier five. Three of the 133 could not be cloned.
2. A script then dropped projects without a usable module, and those of whose modules more than half are
   copies from another family. A module is a copy if half of its sampled runs of eight tokens occur in one earlier module.
   Single copies in the other projects are left out too, by their hashes in `near_copies`. `bench.corpus pin` does this.
3. Of the 107 families left, the script took all 19 with an `` `ifdef FORMAL `` section in the file of a sampled module. It
   added others in the order of their salted hash up to 50 families. No other property of a project counted.

Nobody opened a source file for this, and no front end, translator or prover ran on any of them. The scripts
read the files only to index them and to count such sections and port names.

All of the set is held out. It is no copy of the earlier mix: 146 modules are in files with
an `ifdef FORMAL` section, where the earlier held-out sets gave 9, 5 and no suites that translate, and 317 are in files with names
like those of AXI, Wishbone, APB or ready/valid ports. So its rates do not compare one to one with those of the earlier
sets. The comparison that counts is the old translator on the same modules.

### Pass marks, frozen December 25, 2026

These were set before any run on `heldout-4`. The old translator, commit `4956507`, is scored on the
same modules with the same benchmark, and its score stands beside each mark.

| Measure | Mark | Third set | Field of the totals |
|---|---:|---:|---|
| Acceptance of eligible modules | at least 98.5% | 98.6% | `acceptance` |
| Simulation | no disagreement without a declared reading | 4 | `mismatch` in `simulation` |
| Sequential designs with an invariant or assertion proved | at least 70% | 57% | `proved_rate` |
| Visible injected faults caught | at least 80% | 71% | `visible_caught_rate` |
| Interface rules decided, meaning proved or broken by a run that Lean checked | at least 85% | 66% | `rules_decided_rate` |
| Assertions of the authors decided in the same sense | at least 65% | none | `assertions_decided_rate` |

**`heldout-4` is scored once, on all of its modules, at one commit chosen beforehand.** A miss is
published as a miss. A second look needs its reason written down and is labelled as a second look.

How the counts work, also fixed beforehand:

* The rates for rules and faults have the denominators of the tables below: designs whose proof Lean finished.
  `rules_written` also counts the rules of designs that ran out of time or memory, and is published beside them.
  *Correction of December 26, 2026, after the run:* it counts those of designs whose Lean proof failed. The rules of a design that was stopped at the time or memory limit are in neither number.
* A rule or assertion that fails on a run without a checked proof of that run counts as undecided.
* The rate for assertions counts every assertion of each suite whose search finished, also if Lean did not.
  Suites that do not translate or whose search ran out of time or memory are in `grades`.
* `harness error` in `grades` is an error of the benchmark itself. A run with one needs an explanation. An
  `inconclusive` simulation is no disagreement, but its number is published too.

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

## The fourth held-out set, scored December 26, 2026

This is the one scored run of `heldout-4`, on all 888 modules. The tool was frozen at `b60a534` and
[named beforehand](https://github.com/ANRGUSC/verilog2lean/pull/9#issuecomment-8093895562). Old is `4956507`. The benchmark of `6858167` graded both on the same modules with the same limits.

| Measure | Mark | Old | New | Mark met |
|---|---:|---:|---:|---|
| Acceptance of eligible modules | at least 98.5% | 653 of 662 (98.6%) | 653 of 662 (98.6%) | yes |
| Disagreements with simulation without a declared reading | none | 2 | **2** | **no** |
| Sequential designs with an invariant or assertion proved | at least 70% | 315 of 509 (61.9%) | **357 of 509 (70.1%)** | yes, by one design |
| Visible injected faults caught | at least 80% | 2,975 of 4,248 (70.0%) | **3,707 of 4,333 (85.6%)** | yes |
| Interface rules decided | at least 85% | 202 of 233 (86.7%) | **293 of 331 (88.5%)** | yes |
| Assertions of the authors decided | at least 65% | 1,514 of 1,960 (77.2%) | 1,534 of 1,985 (77.3%) | yes |

Runs, old and new: translation [51955942925](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955942925), [51955088975](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955088975); proofs [51955925147](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955925147), [51955906965](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955906965);
rules [51955937079](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955937079), [51955919342](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955919342); assertions [51955931220](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955931220), [51955913288](https://github.com/ANRGUSC/verilog2lean/actions/runs/51955913288).

**Theorems.** Lean checked everything that counts as proved here, and every run that counts in the rates as breaking a rule or an assertion.

* *Invariants.* The mark is met by one design, and runs of the same tool differ by about two in a hundred designs. So read it as about 70%, not as above 70%. The gain of
  42 designs over the old tool is far larger than that.
* *Rules.* 250 proved and 43 broken by a run, against 188 and 14. The new tool finishes many designs for which the old one ran out of memory, 2 against 16, so the two
  rates have different denominators. One design with 10 more rules ended with an error of Lean. With them,
  85.9% of 341 are decided. The rules of the 2 designs that ran out of memory are in neither number.
* *Failures in the run for rules.* Together with the authors' assertions in the same modules, the new tool found 84, of which Lean checked 82. Icarus could replay 80 on the source and
  **confirmed 46**. The other 34 were not confirmed, and the cause was not studied. 22 of the failures depend on inputs that belong to no recognized interface. The totals do not say how many of these
  are rules. A broken rule is no proof of a bug.
* *Assertions of the authors.* 1,321 proved and 213 false on some run, against 1,334 and 186, of which 6 were not checked. **There is no gain in the rate.** The old tool lost 5 suites to its memory
  limit and the new one none, but the new tool does not translate 3 more, 37 against 34. In 55 of the 83 suites every assertion is proved, against 58 of 86.
* *Queues.* **Slightly worse:** a queue is proved in 13 designs, against 16. In earlier held-out sets no queue was found.
* *Lost.* 7 designs exceeded the memory limit in the proofs, against 12, and count as misses. Designs that are not translated leave the denominators: 225 with both tools in the proofs, and in
  the run for rules 472 against 469. Faults are only put into designs with a proof that Lean finished.

**Acceptance and simulation.** 221 modules do not elaborate alone, and 5 have nothing to observe. Of the 653 accepted models, 555 agree with simulation, 5 of them up to open bits and one where Icarus sides with
the model against Verilator. One differs under a declared reading. 78 were skipped, 15 were too slow, one ended with an error in Lean and one is undecided.
**Two disagree, as with the old tool. They may be wrong models.** Nobody has opened them, so their cause is not known.

The set has more modules with their authors' assertions than earlier sets, so its rates do not compare one to one with theirs. Six runs that were requested before the
eight above were [cancelled before any design was graded](https://github.com/ANRGUSC/verilog2lean/pull/9#issuecomment-8094292906), because the setup used up the time of the first designs. `heldout-4` is spent now. The next round needs a new set.

## Proof coverage, December 26, 2026

This round looks for more facts about designs that nobody tuned the tool for. **All sets here are open.** The retired
held-out sets are split by project into two halves. Rows of the *tune* half were read during the work. Of the *check* half
only totals were printed. Both halves were held-out sets of earlier rounds, so neither is a new held-out result. That is [the section above](#the-fourth-held-out-set-scored-december-26-2026).

Old is commit `4956507`, new is `8449634`. Both ran on the same modules with the same limits. For
proofs with faults these are 200 seconds for Lean and 600 seconds for the whole design.

### Theorems

Each number counts only what Lean checked. A rate has all sequential designs below it, also those that ran out of time.

| Open set | Measure | Old | New | Runs, old and new |
|---|---|---:|---:|---|
| Check half, every 3rd module | Sequential designs with an invariant | 41 of 78 (52.6%) | **50 of 78 (64.1%)** | [51905788090](https://github.com/ANRGUSC/verilog2lean/actions/runs/51905788090), [51944093842](https://github.com/ANRGUSC/verilog2lean/actions/runs/51944093842) |
| | Visible faults caught | 479 of 641 (74.7%) | **601 of 654 (91.9%)** | the same |
| Tune half, every 3rd module | Sequential designs with an invariant | 82 of 135 (60.7%) | 94 of 136 (69.1%) | [51895587236](https://github.com/ANRGUSC/verilog2lean/actions/runs/51895587236), [51944097886](https://github.com/ANRGUSC/verilog2lean/actions/runs/51944097886) |
| | Visible faults caught | 735 of 1,149 (64.0%) | 993 of 1,174 (84.6%) | the same |
| Check half, every 2nd module | Rules of interfaces decided | 25 of 26 | 26 of 26, at `de0b213` | [51905790021](https://github.com/ANRGUSC/verilog2lean/actions/runs/51905790021), [51908857726](https://github.com/ANRGUSC/verilog2lean/actions/runs/51908857726) |
| Tune half, all modules | Rules of interfaces decided | 69 of 159 (43.4%) | 157 of 212 (74.1%) | [51895584736](https://github.com/ANRGUSC/verilog2lean/actions/runs/51895584736), [51944099776](https://github.com/ANRGUSC/verilog2lean/actions/runs/51944099776) |
| Development suites | Assertions of the authors decided | 1,512 of 1,903 (79.5%) | 2,547 of 3,408 (74.7%) | [51895592281](https://github.com/ANRGUSC/verilog2lean/actions/runs/51895592281), [51944095854](https://github.com/ANRGUSC/verilog2lean/actions/runs/51944095854) |

**The two rates in the last row do not compare.** Nine of the 47 suites exceeded the memory limit with the old tool, and such suites leave
the denominator. The new tool finishes all 47. It proves 2,508 assertions and breaks 39, against 1,506 and 6.

The number of sequential designs and of visible faults differs a little between runs. A few modules near a time limit of a front end
translate in one run and not in the next, and only designs with a checked proof get faults. A run at the earlier commit `2619b12` gave 49 of 79 on
the check half and 96 of 137 on the tune half. So a difference of two designs says nothing.

*Invariant* means at least one nontrivial invariant or assertion. The rules and the assertions of authors count as decided if they are proved,
or broken by a run that Lean checked. Acceptance by the translator and agreement with simulation were not measured here.
This round changed neither.

### If Lean runs out of time

The old tool lost every fact of a design whose file Lean did not finish. The new one puts the invariants first and keeps what is finished,
see [the description](../docs/invariants.md#when-leans-time-ends). `cut_short` in the totals counts such designs. They count as
proved only with theorems that Lean finished, and an assertion that it did not reach counts as open.

In the runs above this kept two designs of the check half, two of the tune half and one with rules. An earlier commit, `de0b213`, lost four, two and none of
these to a Lean timeout, and the suite `axilsingle`, whose 466 proved assertions are now in the table. Most of its time went into giving each
of 2,000 facts a theorem of its own. That step is now much faster.

### Designs that have no invariant

At `de0b213`, 45 of the 136 sequential designs in the tune sample had only facts about single cycles, or nothing.
For each we asked whether every combination of register values can occur. If so, no condition on the registers alone holds in every cycle.

| Result | Designs |
|---|---:|
| Every combination occurs | 24 |
| Random combinations that were tried all occur, no proof for the rest | 5 |
| The tool now finds an invariant, for two of them after an enable has loaded a table | 4 |
| Not decided | 12 |

Of the 24, z3 proved for 15 that the inputs take any state to any other in the same number of cycles. For 6 memories it
proved this word by word, and for 3 designs with at most 10 bits of state a solver reached every value from the start.
These are checks by a solver, not theorems in Lean. **This number stands beside the measure and does not change it.** The frozen mark
for `heldout-4` has all sequential designs in its denominator, and a design without any invariant counts as a miss.

### Time

Minutes of grading, summed over all machines, with four designs at a time on each:

| Set | Modules | Old | New |
|---|---:|---:|---:|
| Check half, proofs | 198 | 55 | 40 |
| Tune half, proofs | 273 | 61 | 73 |
| Tune half, rules | 818 | 166 | 130 |
| Development suites | 76 | 128 | 82 |

This is about 50 to 65 seconds for each module of the first two sets, with both tools. With the new tool a sequential design of the tune half takes 27 seconds in the
median, 71 on average and 574 at most, with its 12 faults. Machines differ, so small differences mean little.

### What got worse, and what stays open

* `scr1_pipe_csr` had an invariant in two runs of the tune half and none in the last one. The search depends on the time that it gets.
* Three suites have fewer proved assertions than at `2619b12`: `axildouble` 255 instead of 287, `dblfetch` 67 instead of 87, `axisbroadcast` 6 instead of 13. The
  large suites change in this way from run to run.
* Of the 55 open rules, two were broken by a run that Lean did not check.
* Facts about memories above about 2,000 bits are not tried, so a fault in their write enable goes unnoticed.
* 35 of the others belong to one Wishbone crossbar, `conbus5x6`.
* In the rules track three modules of the tune half still exceed the memory limit and one the time limit, so their results are lost. For
  `rr_arbiter` and `io_interconnect` Yosys itself needs more than 6 GB. For `tmu2` it is the search and Lean together, and `AXI_Interconnect` runs
  out of time. One design of the check half exceeds the memory limit with both tools.
