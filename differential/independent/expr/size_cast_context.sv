module size_cast_context (
  input  logic [7:0] a, b,
  output logic [8:0] in_cast, in_cat,
  output logic [15:0] prod_in, prod_cat,
  output logic [5:0] half,
  output logic gt
);
  assign in_cast  = 9'(a + b);
  assign in_cat   = 9'({a + b});
  assign prod_in  = 16'(a * b);
  assign prod_cat = 16'({a * b});
  assign half     = 5'((a + b) >> 1);
  assign gt       = 9'(a + b) > 9'd255;
endmodule
