module two_edges_two_clocks (
  input  logic cp, cn, rp, rn,
  input  logic [3:0] d,
  output logic [3:0] p, n
);
  always_ff @(posedge cp) if (rp) p <= 4'd1; else p <= n + d;
  always_ff @(negedge cn) if (rn) n <= 4'd2; else n <= p - d;
endmodule
