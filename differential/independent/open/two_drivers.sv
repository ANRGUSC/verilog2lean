module two_drivers (
  input  wire [3:0] a, b,
  output wire [3:0] y
);
  assign y = a;
  assign y = b;
endmodule
