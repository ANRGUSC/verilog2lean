# Checking the rules of an interface

```sh
python3 -m verilog2lean.interfaces tests/interfaces/lite.sv --top lite --out build/Lite.lean
```

[Facts found automatically](invariants.md) say what a design does. This command
checks something that a design should do, and nobody has to write it down: the
rules of the standard interfaces that it has. For a correct AXI4-Lite slave it prints

```text
Checker: build/lite_rules.sv
Interfaces: AXI axi
  proved  bvalid stays 1 until bready is 1
  proved  bvalid only answers a write whose address and data were accepted, at the latest in the same cycle
  ...
```

With `-P WAIT=0` the [same slave](../tests/interfaces/lite.sv) takes an address for a whole write:

```text
  FAILS   bvalid only answers a write whose address and data were accepted, at the latest in the same cycle, see sample 2 of its run
          Icarus Verilog on the source: confirmed, test bench build/LiteProof_failure_1.sv
```

Each rule ends in one of three ways:

* **proved** for every cycle and every input that meets the assumptions, as a Lean theorem about the model.
* **FAILS** with a run. Lean checks that the rule is false on it, and that it
  meets all assumptions. Icarus Verilog replays it on the source, without the model.
* **open**: neither a proof nor a failure within the search.

## The checker

The command writes ordinary SystemVerilog around the design, with an assertion for
each rule that the design must obey. **Read it to see what was checked.**
For rules that the surroundings must obey, it writes assumptions. So a slave is
only judged with a master that follows the protocol.

| Interface | Rules for the design |
| --- | --- |
| AXI4, AXI4-Lite | A valid signal and its contents stay until accepted. No request or answer directly after a reset. Answers belong to accepted requests. |
| AXI-Stream | A valid signal and its contents stay until accepted. No word directly after a reset. |
| Wishbone, classic and pipelined | Answers belong to requests. A master keeps its request until the answer. |
| APB master | The order of select and enable, and stable contents during a transfer. |
| Other valid/ready pairs | A request and its contents stay until accepted. |
| FIFO ports | Never empty and full at once, empty when all words have left, and full only with words inside. Its users are assumed not to push when full or pop when empty. |

The last two rows follow common conventions. No
standard demands them, and the report marks them `(convention)`. A design may break such a
rule on purpose.

Where a standard can be read in two ways, the design gets the milder reading and the
surroundings the strict one. For example a design may answer in the same cycle as the
request, while its surroundings are assumed to answer later, since AXI forbids paths
from inputs to outputs without a register.

## Reading a failure

A failure is a question to a person, not a verdict:

* The tool recognizes interfaces by port names. A port can have such a name and another meaning.
* Nothing is assumed about inputs that belong to no recognized interface. If a
  failure depends on them, the command lists them. The real surroundings may never drive them so.
* The run may need a behavior of the other side that is allowed and unusual.

## Limits

* One clock, and ports with plain names. No bidirectional or structured ports.
* Not checked: burst lengths against `awlen` and `arlen`, transaction identifiers and
  their order, exclusive accesses, `tkeep` patterns, and that an answer arrives at all.
* A checked rule says nothing about the data. A register slice that loses words can
  obey every rule above. [Queue theorems](invariants.md#queues) cover that.
* The checker assumes fewer than 254 open requests at a time.
