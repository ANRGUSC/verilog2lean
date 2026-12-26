# 5. Your own design

The translator would rather refuse a design than guess what it means. This page shows typical
refusals and what to do about each.

## Start with `--auto`

Save this as `pulse.sv`. It has an asynchronous reset.

<!-- file: pulse.sv -->
```systemverilog
module pulse #(parameter WIDTH = 4) (
    input  logic clk, rst_n, go,
    input  logic [WIDTH-1:0] length,
    output logic out
);
    logic [WIDTH-1:0] left;

    assign out = left != 0;

    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) left <= '0;
        else if (go) left <= length;
        else if (out) left <= left - 1'b1;
endmodule
```

Without options the translator accepts only one clock and synchronous resets.

<!-- exit: 1 -->
```sh
verilog2lean pulse.sv --top pulse --out build/Pulse.lean
```

<!-- numbers may differ -->
```text
Translation or verification failed: unsupported cell $adffe at $auto$ff.cc:337:slice$15
The option --events admits this, or --auto finds every option that is needed.
```

`$adffe` is the name that Yosys gives to a register with an asynchronous reset. `--auto` adds the option and tells you.

```sh
verilog2lean pulse.sv --top pulse --auto --out build/Pulse.lean
verilog2lean invariants build/Pulse.lean --out build/PulseProof.lean
```

<!-- numbers may differ -->
```text
...
  events: unsupported cell $adffe at $auto$ff.cc:337:slice$15
...
Premise: rst_n = 0 at the first sample
...
```

**Read the options that `--auto` lists.** Each changes what a theorem says. With `--events`, a sample is no
longer a clock cycle: a clock edge may or may not happen in it. So a fact now says `clk.rising` where it needs
an edge. [This table](../translation.md#strict-and-automatic-settings) explains every option.

## Parameters, macros and several files

```sh
verilog2lean pulse.sv --top pulse -P WIDTH=6 --auto --out build/Pulse6.lean
```

A proof is about one set of parameters. Run it again for each set that you use. List all source files of the design, name
include directories with `-I`, and macros with `-D`. A name can have no spaces.

## An open value

The result of a division by zero is unknown. The strict settings refuse it. Save this as `average.sv`.

<!-- file: average.sv -->
```systemverilog
module average (
    input  logic [7:0] sum, count,
    output logic [7:0] mean
);
    assign mean = sum / count;
endmodule
```

```sh
verilog2lean average.sv --top average --auto --out build/Average.lean
```

<!-- numbers may differ -->
```text
gates=1 registers=0 outputs=1 choices=1 events=0 excluded_prints=0
...
```

The line after it names the option `nondet` and the reason. The JSON file beside the model keeps both:

```sh
grep -o "division by zero" build/Average.json
```

```text
division by zero
```

`choices=1` means that the model has one value that can be anything. Every theorem holds for all of its values.

## A refusal that you should fix

Save this as `clash.sv`. Two drivers fight over one wire.

<!-- file: clash.sv -->
```systemverilog
module clash (
    input  logic a, b,
    output wire  y
);
    assign y = a;
    assign y = b;
endmodule
```

<!-- exit: 1 -->
```sh
verilog2lean clash.sv --top clash --auto --out build/Clash.lean
```

```text
...
Warning: multiple conflicting drivers for clash.\a:
module input b[0]
module input a[0]
...
```

No option admits this. The design has a bug.

## What the messages mean

| Message | What to do |
| --- | --- |
| names an option | Read what the option assumes. If you agree, pass it or use `--auto`. |
| `multiple conflicting drivers`, `combinational cycle` | Fix the design. |
| `is read elsewhere, so simulators may disagree` | A clocked process assigns with `=`. Use `<=`, or accept `--edge-order`. |
| `not in the sensitivity list` | Use `always_comb` or `always @*`, or accept `--full-sensitivity`. |
| `not found`, `not a valid top-level module` | A file is missing, or the name after `--top` is wrong. |
| `Not supported: ... concurrent assertion with` | Only [simple](../translation.md#concurrent-assertions) `assert property` statements are read. |
| a syntax error of Yosys | Install the [slang front end](../install.md), which reads much more SystemVerilog. |
| `no fact or assertion within the search limits` | The design translated, and nothing was proved. |

## Before you rely on a result

* Check that the premise fits. Most facts begin with a reset.
* Check that the assumptions fit. `--auto` lists its options, and `build/NAME.json` keeps them.
* Remember that the step from the source to the model is tested and not proved. This command has two independent front
  ends read the source, and asks Yosys to prove that they agree. It needs the slang front end.

```sh
verilog2lean crosscheck build/Pulse.lean
```

<!-- numbers may differ -->
```text
{
"status": "equivalent",
...
```

Next: [a system from its blocks](6-composition.md).
