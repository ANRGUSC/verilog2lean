module fixed_point (
  input  logic clk, rst,
  input  logic signed [7:0] x, k,
  output logic signed [11:0] rnd, flr,
  output logic signed [7:0] tz,
  output logic signed [11:0] acc
);
  logic signed [15:0] p;
  assign p   = x * k;
  assign rnd = (p + 16'sd8) >>> 4;
  assign flr = p >>> 4;
  assign tz  = x / 16;
  always_ff @(posedge clk)
    if (rst) acc <= '0;
    else acc <= acc - (acc >>> 2) + x;
endmodule
