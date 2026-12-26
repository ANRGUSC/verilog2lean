module incomplete_sensitivity (
  input  wire s,
  input  wire [3:0] a, b,
  output reg [3:0] y
);
  always @(a or s)
    if (s) y = a; else y = b;
endmodule
