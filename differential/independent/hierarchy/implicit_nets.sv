module in_add (input wire [3:0] a, b, output wire [3:0] s, output wire c);
  assign {c, s} = a + b;
endmodule
module implicit_nets (
  input  wire [3:0] a, b,
  output wire [3:0] y,
  output wire c, z
);
  in_add u0 (.a(a), .b(b), .s(narrow), .c(carry));
  in_add u1 (.a(narrow), .b(b), .s(y), .c());
  assign c = carry;
  assign odd = a[0] ^ b[1];
  assign z = odd;
endmodule
