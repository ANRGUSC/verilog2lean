module intra_delay (
  input  wire clk, rst,
  input  wire [3:0] d,
  output reg [3:0] q,
  output wire [3:0] y,
  output reg [3:0] late
);
  assign #2 y = q ^ d;
  always @(posedge clk) if (rst) q <= #1 4'd0; else q <= #1 d;
  // blocked for three units after each edge, then samples d
  always @(posedge clk) begin
    #3 late = rst ? 4'd0 : d;
  end
endmodule
