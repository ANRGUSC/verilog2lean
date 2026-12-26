# Systems from blocks

```sh
python3 -m verilog2lean.compose examples/compose/blocks.sv examples/compose/systems.sv examples/compose/views.sv \
  --top pipeline --folder build/system \
  --function scale_wires=scale_function --function scale_steps=scale_function
```

The [top module](../examples/compose/systems.sv) connects a FIFO, an arithmetic stage and an output
register, all with `valid`, `ready` and `data`. The command prints

```text
FifoCount: contract holds: in -> out, at most 8 words inside (mem with count words)
ScaleWires: contract holds: in -> out, at most 0 words inside (no word inside)
SlotHalf_W10: contract holds: in -> out, at most 1 word inside (one word, which shows)
Pipeline: contract holds for the flat circuit: in -> out, at most 9 words inside
Reset: rst, active high by its name. The option --reset-level sets it
```

Each line with `contract holds` is a Lean theorem about every infinite run. The first three are about each module alone.
The fourth is about the whole translated top module. It has two parts. The system theorem uses only the first three
contracts and never looks at the registers or gates of a block. A separate check compares the flat top module
with the connected blocks. So if you exchange a block, the system theorem stays. You prove the contract of the new block, and the tool runs the check of the flat top module again.

## The contract

[Contract.lean](../Verilog2Lean/Contract.lean) defines it with the wires at the ports only. A word
passes in each cycle in which `valid` and `ready` are high and the reset is not active. `log` lists the words
that have passed since the last reset. `Stage cap f` says, for a block with one input `x` and one output `y`:

| Part | Statement | It assumes |
| --- | --- | --- |
| `order` | What left is a beginning of what entered, with `f` applied to each word. Nothing is lost, repeated, changed or moved. | nothing |
| `bounded` | At most `cap` words are inside. | nothing |
| `held` | A word on offer at `y` stays, unchanged, until it is taken. | `x` holds its word in the same cycle |
| `accepts` | `x` is not refused forever. | no more resets, `x` holds its words, and `y` is willing |
| `delivers` | At some time as many words have left as had entered by cycle n, for every n. | the same |

`y` is *willing* (`Willing`) if again and again there is a cycle in which it takes the word on offer, or
no word is on offer. The gaps have no bound. All parts speak about cycles with an active reset somewhere
before them, because registers start with any value. A further reset empties the lists and starts anew.

`Stage.response` puts the parts together: every word on offer enters, and leaves some day as `f` of it, at its place in the order.

`Join c d f g` is the contract of a block that merges `x` and `y` into `z`. The words that left are a
mixture of beginnings of both inputs, at most `c` words of `x` and `d` of `y` are inside, and
no source waits forever, whatever the other one does.

The contract does not say how many cycles a word takes, or how many words a block can take while the receiver refuses.

## Connections

[Compose.lean](../Verilog2Lean/Compose.lean) defines components with any type of state.
In each cycle a component computes its forward outputs (`valid`, `data`) from its state and its forward
inputs, and then its backward outputs (`ready`), which may also depend on the backward inputs.
So a path from `ready` to `valid` inside a block is impossible by the types. All other combinational paths are
allowed, for example an input `ready` that depends on the output `ready` in the same cycle.

| Theorem | Content |
| --- | --- |
| `Comp.run_exists`, `Comp.run_unique` | Any connection has exactly one value for each wire in each cycle, for every first state and all that comes in. |
| `Comp.seq_behaves`, `Comp.par_behaves` | The runs of connected components are exactly the runs of the parts that agree on the wires between them. So what holds for a block in all surroundings holds inside every system. |
| `Comp.loop_behaves` | The same for a loop through a block whose forward outputs come from registers. |
| `circular`, `Comp.loop_circular` | Assumptions may go round in a circle if each step of the circle takes a clock edge or follows a combinational path without a cycle. |
| `Comp.Refines.seq`, `Comp.Refines.meets` | A refined block refines the system around it, and keeps every contract. |
| `stage_seq`, `par_join`, `join_seq` | The contracts of two connected blocks give the contract of both together. |

The system theorems quantify over all components, whatever their states are:

```lean
theorem pipeline {m n k : Nat} {f : α → β}
    {buffer : Comp Bool (Stream α) (Stream α)} {transform : Comp Bool (Stream α) (Stream β)}
    {slot : Comp Bool (Stream β) (Stream β)}
    (hb : buffer.Meets (stage m id)) (ht : transform.Meets (stage n f)) (hs : slot.Meets (stage k id)) :
    (buffer ⋙ transform ⋙ slot).Meets (stage (m + (n + k)) f)
```

`funnel` is the same for two buffers, a merge, a transform and a slot. In [Swap.lean](../examples/compose/Swap.lean)
these two theorems prove five translated systems. They have two FIFOs, two output buffers, two versions of the arithmetic and
two merges, with other registers each. `safe` and `live` in the same file spell out what follows for the RTL.

## From RTL to a component

[Block.lean](../Verilog2Lean/Block.lean) turns a translated circuit into a component by the numbers of its pins.
`Block.meets_iff` says that a contract of the component is the same as one of all runs of the
circuit. The kernel checks that no other input matters and that no path leads from `ready` to `valid`.

[Elastic.lean](../Verilog2Lean/Elastic.lean) derives the contract from rules about two successive samples.
A solver proves the rules and the kernel replays the proof, as for [automatic proofs](invariants.md).
The rules need to know which words are inside a block. The tool tries common buffers. For others you say it.

## The flat circuit

The translation of the top module has no instances left. [Attach.lean](../Verilog2Lean/Attach.lean) shows for each instance:
take any run of the flat circuit and read it at the ports and registers of the instance. This is a
run of the module, as translated alone. The kernel checks one cycle, for all states and inputs, and the rest is
induction over time. Then `refines` says that the flat circuit can show nothing that the connected
blocks cannot show, and `contract` carries the contract over. The connected blocks have only one run for each first
state and input, so the outputs of both are equal in every cycle.

In a generated file such as `build/system/Pipeline.lean`:

* `refines`: the flat circuit refines the connected blocks.
* `system_contract`: the contract of the connected blocks, from the contracts of the blocks alone.
* `contract`, `every_run`: the contract of the flat circuit, as a component and for its samples.
* `pins`: the samples at the ports are the inputs and observed outputs of the compiled model.

## Your own blocks

One block, with its contract in `build/Skid.lean`:

```sh
python3 -m verilog2lean.contract skid.sv --top skid --out build/Skid.lean
```

1. Name the ports `<stream>_valid`, `<stream>_ready` and `<stream>_data`, or in the styles `valid_i`, `i_valid` and `s_axis_tvalid`.
   A block has one or two inputs and one output. Put further fields of a word, such as `last`, into `data`
   with a module around the block. A block needs one clock and a synchronous reset. A reset whose name ends in `n` is taken as active low.
   The tool prints how it read the reset. For a name such as `rst_in`, set it with `--reset-level high`.
2. If the block changes words, write its function as a module `<block>_function` with one input and one output.
   This is a specification, so read it with care.
3. If the tool finds no proof, say in a module `<block>_view` which words are inside. Its inputs
   have the names of registers or nets of the block. Its outputs are `count` and `word0`, `word1` and so on, the next
   word first. `steps` has to fall in each cycle in which a word is inside and none shows. `rank`
   (or `rank_a` and `rank_b` for inputs `a` and `b`) has to fall in each cycle in which the input waits and
   the receiver does not refuse, and may never grow while it waits. A view is only a hint. Lean rejects the proof if it is wrong.
   [views.sv](../examples/compose/views.sv) has two examples.
4. Connect the blocks in a top module that contains nothing else, and run `verilog2lean.compose`.
   Each block may appear several times. The options `--function BLOCK=MODULE` and `--view BLOCK=MODULE` choose other names.

If there is no proof, the tool looks for a run that breaks the contract:

```text
Reset: rst, active high by its name. The option --reset-level sets it
slot_hurries: NO CONTRACT, the word on offer at out in sample 2 is gone or changed in sample 3, although nobody took it
  sample in_valid in_ready in_data out_valid out_ready out_data
       ...
       2        1        0      ac         1         0       c7
       3        1        0      ac         1         0       ac
Lean checked the run (SlotHurriesBreach.refuted). Icarus Verilog on the source: confirmed.
```

`refuted` says that the block meets no such contract, whatever the capacity ([Breach.lean](../Verilog2Lean/Breach.lean)).
[broken.sv](../examples/compose/broken.sv) has blocks with typical errors. One of them only starves a source. No finite run
shows that, so the tool reports neither a proof nor a failure.

`bash examples/compose/check.sh` runs everything on this page.

## What stays trusted

* The [import](translation.md) of the RTL: Yosys and the Python translation. For a system this is the translation of the
  top module. How the tool finds the instances and their connections needs no trust, since
  the final theorem names only pins of the flat circuit.
* The numbers of the pins in the theorem, listed with their names in the JSON file beside the model, and the function `f`.
* Lean's kernel. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The surroundings have to keep what the table above lists under "It assumes". `order` and `bounded` need nothing of them.

## Limits

* Chains, and two chains that meet in one merge. No forks and no loops between translated blocks, though `Comp.loop` covers them in Lean.
* One clock and a synchronous reset that all blocks share. No inputs beside the streams, clock and reset.
* The search for the words inside knows buffers of up to 64 words. Deep memories make long proofs.
* A product counts only if its second factor is a constant or it is at most ten bits wide.
