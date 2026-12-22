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
