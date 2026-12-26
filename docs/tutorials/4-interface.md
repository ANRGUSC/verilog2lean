# 4. Interface rules

Standard interfaces come with rules. In AXI, for example, `bvalid` must stay 1 until `bready` is 1. You need
not write these rules down. The tool knows them and recognizes the interface by the names of its ports.

## The design

This is a small AXI4-Lite slave with two registers. Save it as `slave.sv`.

<!-- file: slave.sv -->
```systemverilog
module slave (
    input  logic        clk, rst_n,
    input  logic        awvalid, wvalid, bready, arvalid, rready,
    input  logic [3:0]  awaddr, araddr,
    input  logic [31:0] wdata,
    output logic        awready, wready, bvalid, arready, rvalid,
    output logic [1:0]  bresp, rresp,
    output logic [31:0] rdata
);
    logic [31:0] store [0:1];

    // A write needs its address and its data.
    wire write = awvalid && !bvalid;
    assign awready = write;
    assign wready  = write && wvalid;
    assign arready = !rvalid;
    assign bresp = 0;
    assign rresp = 0;

    always_ff @(posedge clk)
        if (!rst_n) begin
            bvalid <= 0;
            rvalid <= 0;
        end else begin
            if (write) begin
                store[awaddr[2]] <= wdata;
                bvalid <= 1;
            end else if (bready) bvalid <= 0;
            if (arvalid && arready) begin
                rdata <= store[araddr[2]];
                rvalid <= 1;
            end else if (rready) rvalid <= 0;
        end
endmodule
```

It has a bug. The comment says what `write` should mean.

## Check the rules

```sh
verilog2lean interfaces slave.sv --top slave --out build/Slave.lean
```

This takes up to a minute.

<!-- numbers may differ -->
```text
Checker: build/slave_rules.sv
Interfaces: AXI axi
  proved  bvalid stays 1 until bready is 1
...
  FAILS   bvalid only answers a write whose address and data were accepted, at the latest in the same cycle, see sample 3 of its run
          Icarus Verilog on the source: confirmed, test bench build/SlaveProof_failure_1.sv
...
```

`write` does not look at `wvalid`. So the slave takes an address alone, stores whatever is on
`wdata`, and answers. You can replay the run as in [tutorial 3](3-counterexample.md).

## Fix it

```sh
sed -i.old 's/awvalid \&\& !bvalid/awvalid \&\& wvalid \&\& !bvalid/' slave.sv
verilog2lean interfaces slave.sv --top slave --out build/Slave.lean > build/rules.txt
cat build/rules.txt
! grep -E "FAILS|open" build/rules.txt && echo "no rule is broken or open"
```

```text
...
  proved  bvalid only answers a write whose address and data were accepted, at the latest in the same cycle
...
no rule is broken or open
```

## Read what was checked

`build/slave_rules.sv` is ordinary SystemVerilog around your design. Each rule for the slave is an `assert`, and each rule for the
master is an `assume`.

```sh
grep -A 1 "bvalid stays 1 until" build/slave_rules.sv
```

```text
// bvalid stays 1 until bready is 1
always @(posedge clk) if (!(!rst_n)) axi_b_stays: assert (!axi_b_waits || bvalid);
```

* The proof holds only with a master that keeps the assumed rules.
* These are not all rules of AXI. [This page](../interfaces.md) lists what is checked and what is not.
* The rules say nothing about the data. This slave could store every word in the wrong place and still pass.
* A rule marked `(convention)` comes from common practice and from no standard. A design may break it on purpose.

Next: [your own design](5-your-design.md).
