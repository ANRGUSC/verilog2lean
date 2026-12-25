module no_reset_counter (
  input  logic clk, load,
  input  logic [3:0] d,
  output logic [3:0] n, r
);
  always_ff @(posedge clk) n <= n + 4'd1;
  always_ff @(posedge clk) if (load) r <= d; else r <= r + 4'd1;
endmodule
