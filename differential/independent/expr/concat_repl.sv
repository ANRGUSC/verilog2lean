module concat_repl (
  input  logic [3:0] a,
  input  logic signed [3:0] s,
  input  logic c,
  output logic [11:0] r3, nest, sgn_cat,
  output logic co,
  output logic [3:0] sum,
  output logic [7:0] manual_sx, hi_lo
);
  assign r3        = {3{a}};
  assign nest      = {2{a[1:0], {2{c, a[3]}}}};
  assign sgn_cat   = {s, s[1:0]};
  assign {co, sum} = a + s + c;
  assign manual_sx = {{4{s[3]}}, s};
  assign {hi_lo[3:0], hi_lo[7:4]} = {a, s};
endmodule
