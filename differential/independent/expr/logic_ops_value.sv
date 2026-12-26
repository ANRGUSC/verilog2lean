module logic_ops_value (
  input  logic [3:0] a, b,
  input  logic signed [3:0] s,
  output logic y_and, y_or, y_bit, y_if, y_trunc,
  output logic [3:0] add
);
  assign y_and   = a && b;
  assign y_or    = s || a[0];
  assign y_bit   = a & b;
  assign y_trunc = a;
  assign add     = (a && b) + (a || b) + !s;
  always_comb if (a - b) y_if = 1; else y_if = 0;
endmodule
