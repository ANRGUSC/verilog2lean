// Two registers behind AXI4-Lite.
module lite #(parameter WAIT = 1) (
  input clk, input rst_n,
  input awvalid, output awready, input [3:0] awaddr, input wvalid, output wready, input [31:0] wdata,
  output reg bvalid, input bready, output [1:0] bresp,
  input arvalid, output arready, input [3:0] araddr, output reg rvalid, input rready, output reg [31:0] rdata, output [1:0] rresp);
  reg [31:0] r [0:1];
  // With WAIT = 0 the address alone is taken for the whole write.
  wire write = awvalid && (wvalid || !WAIT) && !bvalid;
  assign awready = write, wready = write && wvalid, bresp = 0, rresp = 0, arready = !rvalid;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) begin bvalid <= 0; rvalid <= 0; rdata <= 0; r[0] <= 0; r[1] <= 0; end
    else begin
      if (write) begin r[awaddr[2]] <= wdata; bvalid <= 1; end else if (bready) bvalid <= 0;
      if (arvalid && arready) begin rdata <= r[araddr[2]]; rvalid <= 1; end else if (rready) rvalid <= 0;
    end
endmodule
