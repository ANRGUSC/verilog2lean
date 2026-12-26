module unary_widen (
  input  logic [3:0] a,
  input  logic signed [3:0] s,
  output logic [7:0] neg_u, neg_s, inv_u, inv_s, neg_cat, not_sum, neg_not
);
  assign neg_u   = -a;
  assign neg_s   = -s;
  assign inv_u   = ~a;
  assign inv_s   = ~s;
  assign neg_cat = {-a};
  assign not_sum = !a + a;
  assign neg_not = -(!a);
endmodule
