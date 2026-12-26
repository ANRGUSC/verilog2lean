module divmod_signed (
  input  logic signed [7:0] n, d_in,
  output logic signed [7:0] q, r,
  output logic [7:0] uq, ur,
  output logic signed [9:0] q10
);
  // the divisor is odd, so it is never zero
  wire signed [7:0] d = d_in | 8'sd1;
  assign q  = n / d;
  assign r  = n % d;
  assign uq = n / $unsigned(d);
  assign ur = n % $unsigned(d);
  assign q10 = n / d;
endmodule
