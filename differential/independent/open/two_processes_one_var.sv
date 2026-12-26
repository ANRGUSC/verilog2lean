module two_processes_one_var (
  input  logic clk, rst, sa, sb,
  input  logic [3:0] a, b,
  output reg [3:0] q
);
  always @(posedge clk) if (rst) q <= 4'd0; else if (sa) q <= a;
  always @(posedge clk) if (!rst && sb) q <= b;
endmodule
