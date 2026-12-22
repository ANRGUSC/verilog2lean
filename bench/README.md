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
```

Requirements beyond the main toolchain are Verilator 5, `yowasp-yosys` for the
slang front end and optionally sv2v. A full pass takes about an hour on two
cores.

## Sample and split

[projects.json](projects.json) pins 83 projects. The index takes up to 25
modules from each, chosen by a salted hash, and drops testbenches and
duplicates. This gives 1,595 modules. `manifest_sha256` freezes the list.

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

| Automatic proofs | Sequential designs | Invariant or assertion | Reset values only | Faults caught |
|---|---:|---:|---:|---:|
| Development, every 8th module | 85 | 47 (55%) | 25 | 198 of 816 |
| Held out | 206 | 87 (42%) | 67 | 276 of 1,740 |

Lean rejected no claim as false. Three proofs, two of them in development, ran
out of memory on a shared 8 GB machine. The low catch rate shows that these
invariants describe control state and are no substitute for a specification.
