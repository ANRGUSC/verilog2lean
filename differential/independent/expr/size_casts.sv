module size_casts (
  input  logic signed [7:0] s,
  input  logic [7:0] u,
  output logic [15:0] ext_s, ext_u, trunc_ext, trunc_ext_u, to_byte, via_type, sgn_u, uns_s,
  output logic lt
);
  typedef logic signed [4:0] s5_t;
  assign ext_s       = 12'(s);
  assign ext_u       = 12'(u);
  assign trunc_ext   = 4'(s);
  assign trunc_ext_u = 4'(u);
  assign to_byte     = byte'(u);
  assign via_type    = s5_t'(u);
  assign sgn_u       = signed'(u);
  assign uns_s       = unsigned'(s);
  assign lt          = int'(s) < 0;
endmodule
