module reductions (
  input  logic [4:0] a, b,
  output logic r_and, r_or, r_xor, r_nand, r_nor, r_xnor, sum_or, sum_or_wide,
  output logic [3:0] count, minus_red
);
  assign r_and  = &a;
  assign r_or   = |a;
  assign r_xor  = ^a;
  assign r_nand = ~&a;
  assign r_nor  = ~|a;
  assign r_xnor = ~^a;
  assign sum_or = |(a + b);
  assign sum_or_wide = |(a + b + 6'd0);
  assign count  = &a + |a + ^a;
  assign minus_red = -(&a);
endmodule
