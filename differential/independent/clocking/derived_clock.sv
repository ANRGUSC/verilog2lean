module derived_clock (
  input  logic clk, rst_n,
  input  logic [3:0] d,
  output logic div2, div4,
  output logic [3:0] sum, cap
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) div2 <= 1'b0; else div2 <= ~div2;
  always_ff @(posedge div2 or negedge rst_n)
    if (!rst_n) div4 <= 1'b0; else div4 <= ~div4;
  always_ff @(posedge div2 or negedge rst_n)
    if (!rst_n) sum <= 4'd0; else sum <= sum + d;
  always_ff @(negedge div4 or negedge rst_n)
    if (!rst_n) cap <= 4'd0; else cap <= d;
endmodule
