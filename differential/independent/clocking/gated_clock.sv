module gated_clock (
  input  logic clk, rst, en, test,
  input  logic [3:0] d,
  output logic [3:0] q, free,
  output logic gclk
);
  logic en_l;
  always_latch if (!clk) en_l = en | test;
  assign gclk = clk & en_l;
  always_ff @(posedge gclk or posedge rst)
    if (rst) q <= 4'd0; else q <= q + d;
  always_ff @(posedge clk or posedge rst)
    if (rst) free <= 4'd0; else free <= free + 4'd1;
endmodule
