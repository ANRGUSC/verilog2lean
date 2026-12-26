module nba_swap (
  input  logic clk, rst, go,
  input  logic [3:0] d,
  output logic [3:0] a, b, c
);
  always_ff @(posedge clk) if (rst) a <= 4'd1; else if (go) a <= b;
  always_ff @(posedge clk) if (rst) b <= 4'd2; else if (go) b <= c; else b <= b + a;
  always_ff @(posedge clk) if (rst) c <= 4'd3; else if (go) c <= a; else c <= d;
endmodule
