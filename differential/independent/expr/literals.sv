module literals (
  input  logic signed [7:0] s,
  output logic [15:0] k_sb, k_ub, k_neg_u, k_under, k_shf,
  output logic [15:0] add_s, add_u,
  output logic ge_m1, ge_um1
);
  assign k_sb    = 4'sb1110;
  assign k_ub    = 4'b1110;
  assign k_neg_u = -8'd1;
  assign k_under = 16'b1010_0000_1111_0011;
  assign k_shf   = 8'shF0 >>> 2;
  assign add_s   = s + 4'shF;
  assign add_u   = s + 4'hF;
  assign ge_m1   = s >= -1;
  assign ge_um1  = s >= -8'd1;
endmodule
