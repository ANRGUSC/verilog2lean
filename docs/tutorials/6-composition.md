# 6. A system from its blocks

A larger design is easier to prove in parts. Here each block with `valid` and `ready` gets a contract of its own, and
the contract of the whole system follows from them.

## Two blocks

A word moves in each cycle in which `valid` and `ready` are both high. Save this as `blocks.sv`.

<!-- file: blocks.sv -->
```systemverilog
// Four words with two positions and a count.
module fifo (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [7:0] in_data,
    output logic out_valid, input logic out_ready, output logic [7:0] out_data
);
    logic [7:0] mem [0:3];
    logic [1:0] head, tail;
    logic [2:0] count;
    wire put = in_valid && in_ready, take = out_valid && out_ready;
    assign in_ready = count != 4;
    assign out_valid = count != 0;
    assign out_data = mem[head];
    always_ff @(posedge clk) begin
        if (put) mem[tail] <= in_data;
        if (rst) begin
            head <= 0;
            tail <= 0;
            count <= 0;
        end else begin
            if (put) tail <= tail + 1;
            if (take) head <= head + 1;
            count <= count + put - take;
        end
    end
endmodule

// One register. It takes a new word while the old one leaves.
module slot (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [7:0] in_data,
    output logic out_valid, input logic out_ready, output logic [7:0] out_data
);
    logic full;
    logic [7:0] word;
    assign in_ready = !full || out_ready;
    assign out_valid = full;
    assign out_data = word;
    always_ff @(posedge clk) begin
        if (in_ready) word <= in_data;
        if (rst) full <= 0;
        else if (in_ready) full <= in_valid;
    end
endmodule
```

## The contract of one block

```sh
verilog2lean contract blocks.sv --top slot --out build/Slot.lean
```

```text
slot: contract holds: in -> out, at most 1 word inside (one word, which shows)
Reset: rst, active high by its name. The option --reset-level sets it
```

The tool knows the streams by the names of their ports. The contract says for every infinite run, between two resets:

* The words that leave are the words that entered, in their order. None is lost, repeated or changed.
* At most one word is inside.
* A word on offer at `out` stays until it is taken, if the sender does the same at `in`.
* Every word enters and leaves some day. This needs a sender that keeps its offers, a receiver that does not refuse forever, and no further reset.

**Check the line about the reset.** With the wrong level, the tool looks at another question. A reset called `rst_in`, for
example, would be read as active low, because its name ends in `n`. Then add `--reset-level high`.

## A block that breaks it

This slot overwrites its word whenever a new one is on offer.

```sh
sed 's/if (in_ready) word/if (in_valid) word/' blocks.sv > hasty.sv
```

<!-- exit: 1 -->
```sh
verilog2lean contract hasty.sv --top slot --out build/Hasty.lean
```

<!-- numbers may differ -->
```text
...
slot: NO CONTRACT, the word on offer at out in sample 2 is gone or changed in sample 3, although nobody took it
...
Lean checked the run (HastyBreach.refuted). Icarus Verilog on the source: confirmed.
```

If the tool finds neither a proof nor a run, it says so. That is no verdict.

## Connect the blocks

The top module may contain only blocks, connected port to port. Save this as `top.sv`.

<!-- file: top.sv -->
```systemverilog
module chain (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [7:0] in_data,
    output logic out_valid, input logic out_ready, output logic [7:0] out_data
);
    logic valid, ready;
    logic [7:0] data;
    fifo first (.clk, .rst, .in_valid, .in_ready, .in_data, .out_valid(valid), .out_ready(ready), .out_data(data));
    slot second (.clk, .rst, .in_valid(valid), .in_ready(ready), .in_data(data), .out_valid, .out_ready, .out_data);
endmodule
```

```sh
verilog2lean compose blocks.sv top.sv --top chain --folder build/chain
```

```text
Fifo: contract holds: in -> out, at most 4 words inside (mem with count words)
Slot: contract holds: in -> out, at most 1 word inside (one word, which shows)
Chain: contract holds for the flat circuit: in -> out, at most 5 words inside
...
```

The third line is a theorem about the whole translated top module. The tool did not search for it.
It follows from the two contracts, and from a check that the flat circuit does what the connected blocks do.

## Exchange a block

Now the FIFO gets positions with one more bit, and no count.

```sh
cat > wrap.sv <<'END'
module fifo (
    input  logic clk, rst,
    input  logic in_valid, output logic in_ready, input logic [7:0] in_data,
    output logic out_valid, input logic out_ready, output logic [7:0] out_data
);
    logic [7:0] mem [0:3];
    logic [2:0] rd, wr;
    assign out_valid = rd != wr;
    assign in_ready = !(rd[2] != wr[2] && rd[1:0] == wr[1:0]);
    assign out_data = mem[rd[1:0]];
    always_ff @(posedge clk) begin
        if (in_valid && in_ready) mem[wr[1:0]] <= in_data;
        if (rst) begin
            rd <= 0;
            wr <= 0;
        end else begin
            if (in_valid && in_ready) wr <= wr + 1;
            if (out_valid && out_ready) rd <= rd + 1;
        end
    end
endmodule
END
sed -n '/^\/\/ One register/,$p' blocks.sv > slot.sv
verilog2lean compose wrap.sv slot.sv top.sv --top chain --folder build/wrap
diff <(grep -A 1 "theorem system_contract" build/chain/Chain.lean) <(grep -A 1 "theorem system_contract" build/wrap/Chain.lean) && echo "the same system theorem"
```

```text
...
Chain: contract holds for the flat circuit: in -> out, at most 5 words inside
...
the same system theorem
```

The new FIFO needed a proof of its contract, and the flat circuit was checked again. The theorem that puts the
contracts together is the same, letter by letter.

[Systems from blocks](../composition.md) explains the theorems, merges, blocks that change words, and what stays trusted.
