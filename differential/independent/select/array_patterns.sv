module array_patterns (
  input  logic [3:0] a, b, c, d,
  input  logic [1:0] i,
  output logic [3:0] up, down, copied, dflt
);
  logic [3:0] x [0:3];
  logic [3:0] y [3:0];
  logic [3:0] z [3:0];
  logic [3:0] w [0:3];
  assign x = '{a, b, c, d};
  assign y = '{a, b, c, d};
  assign z = x;
  assign w = '{2: a, default: b};
  assign up     = x[i];
  assign down   = y[i];
  assign copied = z[i];
  assign dflt   = w[i];
endmodule
