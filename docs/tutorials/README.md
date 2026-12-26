# Tutorials

These are for hardware engineers. You need to read SystemVerilog, and you need no
experience with Lean or with proofs. First [install the tools](../install.md) and
check that `verilog2lean doctor` finds everything.

| Tutorial | You learn |
| --- | --- |
| [1. A first proof](1-counter.md) | What a proof about every cycle says, on a counter |
| [2. A FIFO](2-fifo.md) | How the tool finds facts by itself, and why no word is lost |
| [3. A false assertion](3-counterexample.md) | How to get a run that breaks an assertion, and see it in a simulator |
| [4. Interface rules](4-interface.md) | How to check an AXI4-Lite slave without writing an assertion |
| [5. Your own design](5-your-design.md) | What a refusal means, and what to do about it |
| [6. A system from its blocks](6-composition.md) | How contracts of blocks with `valid` and `ready` give one of the whole system |

Each one takes a few minutes and stands alone. Work in an empty directory. In a checkout of
this repository without an installation, write `python3 -m verilog2lean.cli` in place of `verilog2lean`.

Every command here runs in CI, and its output is compared with the text. The names of facts and
their order can differ with another version of Yosys.
