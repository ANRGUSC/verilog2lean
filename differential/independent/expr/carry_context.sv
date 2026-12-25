module carry_context (
  input  logic [7:0] a, b,
  output logic [7:0] avg_lost, avg_kept,
  output logic [8:0] sum9,
  output logic [15:0] cat16, sum16
);
  assign avg_lost = (a + b) >> 1;
  assign avg_kept = (a + b + 0) >> 1;
  assign sum9     = a + b;
  assign cat16    = {a + b};
  assign sum16    = a + b;
endmodule
