# Changelog

Versions follow [Semantic Versioning](https://semver.org). Below 1.0, a minor version may change commands, options and
the names in generated files.

## 0.1.0 (unreleased)

The first version. [The release notes](docs/release-notes/0.1.0.md) say what is proved, what is tested and what is assumed.

### Translation

* Verilog and SystemVerilog to a width-indexed Lean model, by Yosys, slang or sv2v.
* Strict settings by default, and `--auto`, which adds only the options that a design needs and records why.
* VHDL by GHDL, and by a checked reader for a small part of the language.

### Proofs

* Invariants, transitions, reset values and first-in first-out order, found without a hint. Lean's kernel replays the proofs.
* Assertions of the source, `assert property` with bounded delays, and rules of AXI, AXI-Stream, Wishbone, APB, valid/ready and FIFO ports.
* For a false assertion, a run that Lean checks and Icarus Verilog replays on the source.
* Facts that Lean has finished stay when its time ends. [Results on open sets](bench/README.md#proof-coverage-december-26-2026).
* [Results on a fresh held-out set](bench/README.md#the-fourth-held-out-set-scored-december-26-2026), scored once: five of six marks met, and two models that disagree with simulation.
* Contracts of blocks with `valid` and `ready` (`verilog2lean contract`), and of whole systems of such blocks (`verilog2lean compose`).
  For a broken block, a run that Lean checks and Icarus Verilog replays.

### Installation

* A Python package with the command `verilog2lean`, and with the subcommands `setup` and `doctor`.
* A Lake library that other projects can require.
* A Yosys before 0.52 is refused. If a tested one is not installed, the commands use YoWASP Yosys.

### Corrections

These errors were in earlier commits of this repository. Regenerate every model and proof that is older than this version.

* A net with two drivers, and an explicit unknown value, could be fixed to a constant before anything checked them.
* `unique`, `priority`, `full_case` and `parallel_case` dropped the order of the branches.
* A member of a structure could be read as a new net without a driver.
* Races between clocked processes, and incomplete sensitivity lists, were read as in synthesis without a word.
* Yosys reads some constants as negative beside a real number. Such sources now go through slang.
* Yosys 0.52 reads `'1` in a parameter or an enumeration as 1. Such sources now go through slang too.
* A latch beside clocked registers had no time between two clock edges.
* An `assume` in an `initial` block counted in every cycle. **A table of proved assertions of December 23 is withdrawn for this reason.**
* A diagnostic of Yosys behind a file name was not judged.
* YoWASP Yosys does not see `/tmp`. Work there failed, or went to another front end without a word.
* Wrong models of sources that a Yosys parser misreads, such as writes to a part of a memory word or inside a concatenated target. [The list](docs/regression.md#past-wrong-readings) names each with its test.
* With `--sv2v`, shift counts beyond 32 bits were cut.
