// biRISC-V dcache_axi: a write address is lost if WREADY comes before AWREADY.
//
//   git clone https://github.com/ultraembedded/biriscv
//   iverilog -o tb dcache_axi_tb.v biriscv/src/dcache/dcache_axi.v biriscv/src/dcache/dcache_axi_axi.v
//   vvp tb             the slave accepts the data first
//   vvp tb +awfirst    the slave accepts the address first
//
// Tested with commit 6af9c4be5a0807d368eaad5e49af52322e31d073.
`timescale 1ns/1ns
module dcache_axi_tb;

reg         clk = 0;
reg         rst = 1;
reg  [ 3:0] wr = 0;
reg  [31:0] addr = 0;
reg  [31:0] data = 0;
reg         awready = 0;
reg         wready = 0;
wire        awvalid, wvalid, accept;
wire [31:0] awaddr, wdata;

always #5 clk = ~clk;

dcache_axi dut
(
    .clk_i(clk), .rst_i(rst),
    // Requests: single words, no reads
    .inport_wr_i(wr), .inport_rd_i(1'b0), .inport_len_i(8'd0),
    .inport_addr_i(addr), .inport_write_data_i(data), .inport_accept_o(accept),
    // Write channels
    .outport_awvalid_o(awvalid), .outport_awready_i(awready), .outport_awaddr_o(awaddr),
    .outport_wvalid_o(wvalid), .outport_wready_i(wready), .outport_wdata_o(wdata),
    // No response is due before both channels have accepted a write
    .outport_bvalid_i(1'b0), .outport_bresp_i(2'd0), .outport_bid_i(4'd0),
    .outport_arready_i(1'b0), .outport_rvalid_i(1'b0), .outport_rdata_i(32'd0),
    .outport_rresp_i(2'd0), .outport_rid_i(4'd0), .outport_rlast_i(1'b0)
);

// What the slave accepts, in order
reg [31:0] addresses [0:3], words [0:3];
integer    na = 0, nw = 0, i, errors = 0;

always @ (posedge clk)
if (!rst)
begin
    if (awvalid && awready) begin $display("%4t  AW accepted  %h", $time, awaddr); addresses[na] = awaddr; na = na + 1; end
    if (wvalid  && wready)  begin $display("%4t  W  accepted  %h", $time, wdata);  words[nw] = wdata;      nw = nw + 1; end
end

task write(input [31:0] a, input [31:0] d);
begin
    $display("%4t  request      %h to %h", $time, d, a);
    wr = 4'hf; addr = a; data = d;
    @(negedge clk);
    wr = 0;
end
endtask

initial
begin
    repeat (3) @(negedge clk);
    rst = 0;
    @(negedge clk);

    // First write: one channel is ready at once, the other three cycles later
    awready =  $test$plusargs("awfirst");
    wready  = !$test$plusargs("awfirst");
    write(32'h00001000, 32'haaaa0001);
    repeat (3) @(negedge clk);
    awready = 1;
    wready  = 1;
    repeat (4) @(negedge clk);

    // Second write: both channels are ready
    write(32'h00002000, 32'hbbbb0002);
    repeat (4) @(negedge clk);

    if (na != 2 || nw != 2) errors = 1;
    else if (addresses[0] !== 32'h1000 || words[0] !== 32'haaaa0001 || addresses[1] !== 32'h2000 || words[1] !== 32'hbbbb0002) errors = 1;
    $display("Accepted: %0d addresses and %0d data words, expected 2 and 2", na, nw);
    for (i = 0; i < na && i < nw; i = i + 1) $display("The slave writes %h to %h", words[i], addresses[i]);
    $display("%s", errors ? "FAIL" : "PASS");
    $finish;
end
endmodule
