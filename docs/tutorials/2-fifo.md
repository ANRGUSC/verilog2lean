# 2. A FIFO

A FIFO must not lose, repeat or reorder a word. That is hard to write as an assertion, because
it speaks about words that entered many cycles ago. The tool finds and proves it without help.

## The design

Save this as `fifo.sv`.

<!-- file: fifo.sv -->
```systemverilog
module fifo #(parameter W = 8, parameter A = 3) (
    input  logic clk, rst, push, pop,
    input  logic [W-1:0] din,
    output logic [W-1:0] dout,
    output logic full, empty
);
    logic [W-1:0] mem [0:(1<<A)-1];
    logic [A-1:0] wptr, rptr;
    logic [A:0] count;

    assign full = count == (1 << A);
    assign empty = count == 0;
    assign dout = mem[rptr];
    wire put = push & ~full;
    wire take = pop & ~empty;

    always_ff @(posedge clk) begin
        if (put) mem[wptr] <= din;
        if (rst) begin
            wptr <= 0;
            rptr <= 0;
            count <= 0;
        end else begin
            if (put) wptr <= wptr + 1;
            if (take) rptr <= rptr + 1;
            count <= count + put - take;
        end
    end
endmodule
```

## Find the facts

```sh
verilog2lean fifo.sv --top fifo --auto --out build/Fifo.lean
verilog2lean invariants build/Fifo.lean --out build/FifoProof.lean
```

`--auto` lets the translator add the settings that a design needs. This one needs none. The second command
takes up to a minute.

<!-- numbers may differ -->
```text
Premise: rst = 1 at the first sample
  behaviour_0: count <= 8
  behaviour_1: count[2:0] = wptr - rptr
  behaviour_fact_0: full <-> count = 8
...
  behaviour_fact_14: dout = mem[rptr]
...
  behaviour_queue_0_order: mem is a queue: din enters if put, dout leaves if take, in order, with count words inside (while rst = 0)
...
```

Each line is a theorem about every cycle after a reset, for all inputs. The report has three kinds:

* **What the registers can hold.** `count` never exceeds 8, and always agrees with the two pointers. These are
  called *invariants*. A review of the source seldom writes them down, and most bugs break one.
* **What happens in one cycle.** For example, `mem'[wptr] = din` when a word is put in.
* **The queue.** The last line speaks about any number of cycles.

## Read the queue theorem

```sh
grep -A 3 "theorem behaviour_queue_0_order" build/FifoProof.lean
```

```text
...
behaviour_queue_0.left (from_ design s u t) k ++ behaviour_queue_0.words (trace design s u (t+k)) =
behaviour_queue_0.words (trace design s u t) ++ behaviour_queue_0.entered (from_ design s u t) k :=
```

Here `++` joins two lists of words. In plain English, for any cycle `t` and any number of cycles `k`:

> the words that left, then the words still inside = the words inside at first, then the words that entered

So nothing is lost, repeated or swapped. The theorem does not say that a word ever leaves. That
depends on whoever drives `pop`.

## Break it

This FIFO accepts a word even when it is full.

```sh
sed 's/push & ~full/push/' fifo.sv > leaky.sv
verilog2lean leaky.sv --top fifo --auto --out build/Leaky.lean
verilog2lean invariants build/Leaky.lean --out build/LeakyProof.lean > build/leaky.txt
! grep -E "count <= 8|is a queue" build/leaky.txt && echo "no bound and no queue"
```

```text
...
no bound and no queue
```

Both lines are gone. **A missing fact is a hint and not a verdict.** The tool may also miss a fact that is true, for
example because it does not know the way in which a FIFO is built. [This list](../invariants.md#queues) names the ways it knows.

Next: [a false assertion](3-counterexample.md).
