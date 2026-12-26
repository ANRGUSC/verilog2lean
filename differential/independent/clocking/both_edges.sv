module both_edges (
  input  logic clk, rst,
  input  logic [3:0] d,
  output logic [3:0] rise, fall, back
);
  always_ff @(posedge clk) if (rst) rise <= '0; else rise <= d + fall;
  always_ff @(negedge clk) if (rst) fall <= '0; else fall <= rise ^ 4'h3;
  always_ff @(posedge clk) if (rst) back <= '0; else back <= fall;
endmodule
