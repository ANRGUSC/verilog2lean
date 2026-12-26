module divide_by_zero (
  input  logic [3:0] n, d,
  output logic [3:0] q, r, safe
);
  assign q = n / d;
  assign r = n % d;
  assign safe = (d == 0) ? 4'hF : n / d;
endmodule
