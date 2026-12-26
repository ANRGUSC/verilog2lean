module power_op (
  input  logic [3:0] n,
  input  logic [3:0] a,
  input  logic signed [3:0] s,
  output logic [15:0] two_n, cube16,
  output logic [7:0] sq8,
  output logic [3:0] sq4,
  output logic signed [15:0] scube, neg2_n
);
  assign two_n  = 2 ** n;
  assign cube16 = a ** 3;
  assign sq8    = a ** 2;
  assign sq4    = a ** 2;
  assign scube  = s ** 3;
  assign neg2_n = (-2) ** n;
endmodule
