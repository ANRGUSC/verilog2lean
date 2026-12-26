module compare_width (
  input  logic [3:0] a, b, c4,
  input  logic [4:0] c5,
  output logic eq4, eq5, gt_const, inv_eq, inv_eq_wide, minus_big
);
  assign eq4         = (a + b) == c4;
  assign eq5         = (a + b) == c5;
  assign gt_const    = (a + b) > 5'd15;
  assign inv_eq      = ~a == b;
  assign inv_eq_wide = ~a == {1'b0, b};
  assign minus_big   = (a - b) > 8'd15;
endmodule
