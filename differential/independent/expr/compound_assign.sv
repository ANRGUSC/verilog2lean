module compound_assign (
  input  logic [7:0] a, b,
  input  logic signed [7:0] s,
  output logic [7:0] y,
  output logic signed [7:0] z,
  output logic [7:0] w
);
  always_comb begin
    y = a;
    y += b;
    y >>= 1;
    y ^= b;
    y++;
    z = s;
    z >>>= 2;
    z -= 8'sd3;
    w = a;
    w *= b[3:0] + 4'd1;
  end
endmodule
