# 1. A first proof

A simulation shows what a design does on the inputs that you tried. A proof covers all
inputs and any number of cycles. Here is one about a small counter.

## The design

Save this as `counter.sv`. The counter wraps after 11.

<!-- file: counter.sv -->
```systemverilog
module counter (
    input  logic clk, rst, en,
    output logic [7:0] count
);
    always_ff @(posedge clk)
        if (rst) count <= 0;
        else if (en) count <= count == 11 ? 0 : count + 1;
endmodule
```

## Translate it

```sh
verilog2lean counter.sv --top counter --out build/Counter.lean
```

```text
gates=3 registers=1 outputs=1 choices=0 events=0 excluded_prints=0
```

Yosys reads the source and turns it into gates and registers. The tool writes them down in
Lean, a language in which one can state and prove theorems. `build/Counter.lean` is that model.
`build/Counter.json` records how it was made.

## Prove a bound

```sh
verilog2lean prove build/Counter.lean --out build/CounterProof.lean
grep -A 1 "theorem property_1_always" build/CounterProof.lean
```

```text
"status": "checked",
...
theorem property_1_always (s : Env) (u : Nat → Env) (h : u 0 1 2 = 1) (t : Nat) :
design.compiledStateAt s u (t+1) 8 4 ≤ 11 := by
```

Nobody told the tool about the number 11. It found the bound and proved it.
`checked` means that Lean accepted the proof. Read the theorem like this:

| Part | Meaning |
| --- | --- |
| `s` | the values of the registers at power-up, which can be anything |
| `u` | the inputs in every cycle, which can be anything too |
| `u 0 1 2 = 1` | in cycle 0, the one-bit signal number 2 is 1. That is `rst`. |
| `t` | any number of cycles |
| `... (t+1) 8 4 ≤ 11` | after that, the eight-bit signal number 4 is at most 11. That is `count`. |

The numbers of the signals are listed in `build/Counter.json`.

The condition on `rst` matters. Without a reset, the counter may wake up at 200 and stay there.

## Find more facts

Another command looks for everything that it can prove, and says it in plain form.

```sh
verilog2lean invariants build/Counter.lean --out build/CounterFacts.lean
```

<!-- numbers may differ -->
```text
Premise: rst = 1 at the first sample
  behaviour_0: count <= 11
  behaviour_fact_0: rst -> count' = 0
  behaviour_fact_1: rst = 0 and en = 0 -> count' = count
...
Premise: rst = 1 at any sample
  reset_after: reset sets count = 0
```

`count'` is the value one cycle later. A *sample* is one clock cycle.

## Break it

Suppose that someone changes the comparison by mistake.

```sh
sed 's/count == 11/count == 12/' counter.sv > broken.sv
verilog2lean broken.sv --top counter --out build/Broken.lean
verilog2lean invariants build/Broken.lean --out build/BrokenFacts.lean
```

```text
...
  behaviour_0: count <= 12
...
```

The tool reports what the design does. It does not know what you wanted, so it reports the
wrong bound just as calmly. To tell it what you want, write assertions. [Tutorial 3](3-counterexample.md) shows this.

## What you have to trust

Lean checks the proof about the model. It does not check that the model says the same as your source. For that you
trust Yosys and the translator. [Read more about this limit](../translation.md).

Next: [a FIFO](2-fifo.md).
