module mixed_sign (
  input  logic signed [7:0] s,
  input  logic        [7:0] u,
  output logic [15:0] mixed, both,
  output logic lt_mixed, lt_signed, lt_zero, lt_uzero
);
  assign mixed     = s + u;
  assign both      = s + $signed(u);
  assign lt_mixed  = s < u;
  assign lt_signed = s < $signed(u);
  assign lt_zero   = s < 0;
  assign lt_uzero  = s < 8'd0;
endmodule
