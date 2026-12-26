module race_blocking (
  input  logic clk, rst,
  input  logic [3:0] d,
  output logic [3:0] t, y
);
  always @(posedge clk) if (rst) t = 4'd0; else t = d;
  always @(posedge clk) if (rst) y = 4'd0; else y = t;
endmodule
