# 3. A false assertion

Facts say what a design does. An assertion says what you want. If it is
false, the tool shows you a run that breaks it.

## The design

This timer counts down from `length` and then gives a pulse on `done`. Save it as `timer.sv`.

<!-- file: timer.sv -->
```systemverilog
module timer (
    input  logic clk, rst, start,
    input  logic [3:0] length,
    output logic busy, done
);
    logic [3:0] left;

    assign busy = left != 0;

    always_ff @(posedge clk)
        if (rst) begin
            left <= 0;
            done <= 0;
        end else begin
            done <= left == 1;
            if (start) left <= length;
            else if (busy) left <= left - 1;
        end

`ifdef FORMAL
    always_ff @(posedge clk) if (!rst) begin
        done_when_idle: assert (!(done && busy));
    end
`endif
endmodule
```

The assertion says that the timer is never done and busy at once. Can you see how it fails?

## Look for a run

```sh
verilog2lean timer.sv --top timer -D FORMAL --auto --out build/Timer.lean
verilog2lean invariants build/Timer.lean --out build/TimerProof.lean
```

<!-- numbers may differ -->
```text
...
FALSE: assert:done_when_idle (timer.sv:22.9-22.50) fails in sample 9 of a run in the report. Lean checked the run. Icarus Verilog on the source: confirmed.
```

This one line reports two separate checks:

* Lean checked that the run begins with a reset, and that the assertion is false at its end. This is about the model.
* Icarus Verilog ran the same inputs on your source, without the model, and saw the same failure.

## Replay it yourself

The tool wrote a test bench with the inputs of the run. Add a small module that prints the signals and
saves a waveform. Save it as `watch.sv`.

<!-- file: watch.sv -->
```systemverilog
module watch;
    initial begin
        $dumpfile("build/timer.vcd");
        $dumpvars(0, verilog2lean_replay);
    end
    always @(posedge verilog2lean_replay.clk) begin
        $display("start=%b length=%0d left=%0d busy=%b done=%b",
            verilog2lean_replay.start, verilog2lean_replay.length,
            verilog2lean_replay.replayed.left, verilog2lean_replay.replayed.busy, verilog2lean_replay.replayed.done);
        if (verilog2lean_replay.replayed.busy && verilog2lean_replay.replayed.done) $display("busy and done");
    end
endmodule
```

```sh
iverilog -g2012 -s verilog2lean_replay -s watch -o build/timer.vvp build/TimerProof_failure_1.sv watch.sv timer.sv
vvp -n build/timer.vvp | grep -E "start=|busy and" | tail -n 3
ls build/timer.vcd
```

<!-- numbers may differ -->
```text
start=1 length=13 left=1 busy=1 done=0
start=1 length=0 left=13 busy=1 done=1
busy and done
build/timer.vcd
```

You may see another run. Each has the same end. A new `start` arrives in the last cycle of the old count. So the old count
ends, a new one begins, and `done` and `busy` are both 1. You can open `build/timer.vcd` in a waveform viewer such as GTKWave.

## Decide

A counterexample asks you a question: is the design wrong, or the assertion? Here
both answers make sense. If the timer may restart at once, then the assertion is wrong. If it must finish
first, then the design is. Let us say it must finish.

```sh
sed -i.old 's/if (start) left/if (start \&\& !busy) left/' timer.sv
verilog2lean timer.sv --top timer -D FORMAL --auto --out build/Timer.lean
verilog2lean invariants build/Timer.lean --out build/TimerProof.lean
```

<!-- numbers may differ -->
```text
...
Premise: rst = 1 at the first sample
  behaviour_0: assertion assert:done_when_idle
...
```

Now the assertion is proved for every cycle.

An assertion can also end as `open`. Then the tool found neither a proof nor a failure. Treat it as not
checked. If a failure needs inputs that never occur, say so in the source with `assume`. The proof then holds only
under that condition, and the report names it.

Next: [interface rules](4-interface.md).
