module ip_dev (input wire clk, rst, rd, inout wire [7:0] dq);
  reg [7:0] r;
  assign dq = rd ? r : 8'hzz;
  always @(posedge clk)
    if (rst) r <= 8'h5A;
    else if (!rd) r <= dq;
endmodule
module inout_pad (
  input  wire clk, rst, rd,
  input  wire [7:0] wdata,
  output wire [7:0] seen
);
  wire [7:0] dq;
  assign dq = rd ? 8'hzz : wdata;
  ip_dev u (.clk(clk), .rst(rst), .rd(rd), .dq(dq));
  assign seen = dq;
endmodule
