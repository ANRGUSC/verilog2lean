module pt_leaf #(
  parameter P = 0,
  parameter [3:0] T = 0,
  parameter signed [3:0] S = 0,
  parameter integer I = 0
) (
  input  logic [7:0] a,
  output logic [15:0] p, t, s, i,
  output logic lt
);
  assign p  = {P, 1'b1};
  assign t  = a + T;
  assign s  = S;
  assign i  = I / 2;
  assign lt = P < 0;
endmodule
module param_types (
  input  logic [7:0] a,
  output logic [15:0] p0, t0, s0, i0, p1, t1, s1, i1,
  output logic lt0, lt1
);
  pt_leaf #(.P(4'd9), .T(20), .S(9), .I(-5))    u0 (a, p0, t0, s0, i0, lt0);
  pt_leaf #(.P(-3'sd2), .T(-1), .S(-7), .I(9))  u1 (a, p1, t1, s1, i1, lt1);
endmodule
