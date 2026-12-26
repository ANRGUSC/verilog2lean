module precedence (
  input  logic [3:0] a, b, c,
  output logic [7:0] and_eq, add_shift, or_and, tern, sub3, red_mix, not_eq, xor_and
);
  assign and_eq    = a & b == c;
  assign add_shift = a + b << c[1:0];
  assign or_and    = a | b & c;
  assign tern      = a > b ? 1 : b > c ? 2 : 3;
  assign sub3      = a - b - c;
  assign red_mix   = a & &b;
  assign not_eq    = !a == b;
  assign xor_and   = a ^ b & c | a && b;
endmodule
