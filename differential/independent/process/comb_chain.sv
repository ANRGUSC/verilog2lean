module comb_chain (
  input  logic [7:0] a, b,
  input  logic s,
  output logic [7:0] y,
  output logic z
);
  logic [7:0] p, q, r;
  assign z = ^y;
  always_comb y = q + r;
  always @* begin
    r = p;
    if (s) r = p ^ q;
  end
  always_comb begin
    q = p << 1;
    q[0] = s;
  end
  assign p = a & b;
endmodule
