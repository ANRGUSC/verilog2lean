// usb_device usbf_fifo: a push or pop in the cycle of a flush undoes a part of the flush.
//
//   git clone https://github.com/ultraembedded/cores
//   iverilog -o tb usbf_fifo_tb.v cores/usb_device/src_v/usbf_fifo.v
//   vvp tb
//
// Tested with commit cf4d771b5fbfa5ba9a34d58b127af54832c17545.
`timescale 1ns/1ns
module usbf_fifo_tb;

reg        clk = 0, rst = 1, push = 0, pop = 0, flush = 0;
reg  [7:0] data = 0;
wire       full, empty;
wire [7:0] head;
integer    errors = 0, n;

always #5 clk = ~clk;

usbf_fifo #(.WIDTH(8), .DEPTH(8), .ADDR_W(3)) dut
(
    .clk_i(clk), .rst_i(rst), .data_i(data), .push_i(push), .pop_i(pop), .flush_i(flush),
    .full_o(full), .empty_o(empty), .data_o(head)
);

task cycle(input p, input q, input f, input [7:0] d);
begin
    push = p; pop = q; flush = f; data = d;
    @(negedge clk);
    push = 0; pop = 0; flush = 0;
end
endtask

// Three old bytes, then a flush, with or without a push or pop in the same cycle
task check(input p, input q, input integer most);
begin
    rst = 1; @(negedge clk); rst = 0;
    cycle(1, 0, 0, 8'h11); cycle(1, 0, 0, 8'h22); cycle(1, 0, 0, 8'h33);
    cycle(p, q, 1, 8'haa);
    $write("flush, push=%b, pop=%b:  the FIFO then holds", p, q);
    n = 0;
    while (!empty && n < 16) begin $write(" %h", head); n = n + 1; cycle(0, 1, 0, 0); end
    $display("%0s   %0s", n ? "" : " nothing", n <= most ? "ok" : "FAIL: old bytes survive the flush");
    if (n > most) errors = errors + 1;
end
endtask

initial
begin
    @(negedge clk);
    check(0, 0, 0);     // Must be empty
    check(1, 0, 1);     // At most the new byte aa
    check(0, 1, 0);     // Must be empty
    $display("%s", errors ? "FAIL" : "PASS");
    $finish;
end
endmodule
